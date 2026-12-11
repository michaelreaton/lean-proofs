#!/usr/bin/env python3
"""Check that every theorem listed in a project's `Axioms.lean` depends only on the three
standard axioms of Lean's classical mathematics.

    python3 check_axioms.py PROJECT_DIRECTORY

Run it after `lake build` in that directory.

What this is, and what it is not.  It is a quick second reading, for a project you built
yourself from sources you have no reason to distrust, of what Lean records about each theorem.
It runs Lean inside the project: the modules it imports are the project's, their code can run
while they are imported, and the list of theorems comes from the project's own files.  So it
cannot vouch for a project that sets out to deceive it.  The check to rely on there, and the
one that decides whether a result is accepted, is Lean's comparator
(`lake comparator --config comparator.json`): it rebuilds the statement file and the solution
separately, replays every proof in the kernel, and tests each axiom against the list in the
configuration.

`Axioms.lean` is read as a list of names and nothing more.  Each of its lines must be blank,
`module`, `import MODULE`, or `#print axioms NAME`; any other line, a comment included, is an
error.  The check does not run that file.  It writes a Lean file of its own that imports the
same modules and asks Lean for the axioms of each named declaration (`Lean.collectAxioms`),
runs it with `lake env lean`, and passes only if all of the following hold:

* `Axioms.lean` imports exactly the solution module named in the project's `comparator*.json`
  files, names every theorem in those files, and names no theorem twice;
* every name is a declaration of the imported modules;
* Lean exits successfully and writes nothing at all to its error stream;
* Lean's output is exactly one answer for each name, in the same order, and nothing else;
* no answer names an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

(`lake env lean Axioms.lean` still prints the same information for a human reader.)
"""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# A Lean name written without guillemets: components of letters, digits, `_`, `'`, `!`, `?`,
# each starting with a letter or `_`, joined by dots.
COMPONENT = r"[^\W\d][\w'!?]*"
NAME = rf"{COMPONENT}(?:\.{COMPONENT})*"
ROSTER_LINE = re.compile(rf"#print axioms ({NAME})")
IMPORT_LINE = re.compile(rf"import ({NAME})")
ANSWER = re.compile(rf"AXIOMS ({NAME}):((?: {NAME})*)")


def read_roster(text: str) -> tuple[list[str], list[str], list[str]]:
    """The imported modules and the theorem names of `Axioms.lean`, and its unreadable lines."""
    imports, names, bad = [], [], []
    for number, line in enumerate(text.splitlines(), start=1):
        if line == "" or line == "module":
            continue
        if match := IMPORT_LINE.fullmatch(line):
            imports.append(match.group(1))
        elif match := ROSTER_LINE.fullmatch(line):
            names.append(match.group(1))
        else:
            bad.append(f"line {number}: {line[:80]!r}")
    return imports, names, bad


def lean_name(name: str) -> str:
    """A Lean term for the name, built from strings so that nothing in it is parsed as code."""
    term = "Lean.Name.anonymous"
    for part in name.split("."):
        term = f"(Lean.Name.str {term} {json.dumps(part, ensure_ascii=False)})"
    return term


def check_file(imports: list[str], names: list[str]) -> str:
    """The Lean file that reports the axioms of each name."""
    listed = ",\n    ".join(lean_name(n) for n in names)
    return (
        "import Lean\n"
        + "".join(f"import {m}\n" for m in imports)
        + "\nopen Lean Elab Command in\n"
        "run_cmd do\n"
        "  let names : List Name := [\n"
        f"    {listed}]\n"
        "  for name in names do\n"
        "    unless (← getEnv).contains name do\n"
        '      throwError "no declaration named {name}"\n'
        "    let axioms ← collectAxioms name\n"
        '    IO.println (String.intercalate " " (s!"AXIOMS {name}:" :: axioms.toList.map toString))\n'
    )


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    project = Path(sys.argv[1])
    imports, expected, unreadable = read_roster((project / "Axioms.lean").read_text())
    problems = []
    if unreadable:
        problems.append(
            "Axioms.lean may hold only `module`, `import M` and `#print axioms N` lines; found "
            + "; ".join(unreadable[:5])
        )
    if not expected:
        problems.append("Axioms.lean lists no theorem")
    repeated = sorted({n for n in expected if expected.count(n) > 1})
    if repeated:
        problems.append(f"Axioms.lean lists a theorem more than once: {repeated}")
    configurations = sorted(project.glob("comparator*.json"))
    if not configurations:
        problems.append("the project has no comparator*.json file")
    loaded = [json.loads(c.read_text()) for c in configurations]
    stated = [n for config in loaded for n in config["theorem_names"]]
    solutions = sorted({config["solution_module"] for config in loaded})
    if configurations and (len(solutions) != 1 or imports != solutions):
        problems.append(
            f"Axioms.lean imports {imports}, but the comparator files name the solution"
            f" module(s) {solutions}; it must import exactly that module"
        )
    unlisted = [n for n in stated if n not in expected]
    if unlisted:
        problems.append(f"Axioms.lean does not ask about these stated theorems: {unlisted}")
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1

    handle, path = tempfile.mkstemp(prefix="axiom_check_", suffix=".lean", dir=project)
    try:
        with os.fdopen(handle, "w") as file:
            file.write(check_file(imports, expected))
        run = subprocess.run(
            ["lake", "env", "lean", Path(path).name], cwd=project, capture_output=True, text=True
        )
    finally:
        os.unlink(path)
    sys.stdout.write(run.stdout)
    sys.stderr.write(run.stderr)
    if run.returncode != 0:
        problems.append(f"Lean exited with status {run.returncode}")
    if run.stderr:
        problems.append(f"Lean wrote to its error stream: {run.stderr[:200]!r}")
    answers, other = [], []
    for line in run.stdout.splitlines():
        if match := ANSWER.fullmatch(line):
            answers.append((match.group(1), set(match.group(2).split())))
        else:
            other.append(line)
    names = [name for name, _ in answers]
    if names != expected:
        missing = [n for n in expected if n not in names]
        extra = [n for n in names if n not in expected]
        problems.append(
            f"expected one answer for each of {len(expected)} theorems in order, got {len(names)}"
            f" (missing: {missing}; unexpected: {extra})"
        )
    for name, used in answers:
        if not used <= ALLOWED:
            problems.append(f"{name} depends on {sorted(used - ALLOWED)}")
    if other:
        problems.append(f"output that is not an answer: {other[0][:200]!r}")
    for problem in problems:
        print(f"FAIL: {problem}", file=sys.stderr)
    if problems:
        return 1
    print(
        f"OK: {len(expected)} theorems, standard axioms only"
        f" ({len(stated)} stated in {len(configurations)} comparator file(s), all included)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
