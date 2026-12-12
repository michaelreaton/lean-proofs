# Lean proofs

Machine-checked proofs in Lean 4 with Mathlib, one self-contained project per result. Each
project states its theorems in a short file `Challenge.lean` that imports Mathlib only, proves
them in `Solution.lean` from a library in the same directory, and says in its README what is
proved, what is not, and what is known elsewhere.

| Project | Result | Status |
|---|---|---|
| [mertens-disproof](mertens-disproof/) | We proved in Lean 4, using a kernel-checked numerical certificate, that $M(x)>1.09\sqrt{x}$ and $M(x)<-1.09\sqrt{x}$ each occur for arbitrarily large $x$, formalizing Odlyzko and te Riele’s disproof of the Mertens conjecture. | Lean 4 verifies, on its three standard axioms, that the least positive integer n with M(n)² > n is at most exp(10^238), an explicit upper bound far weaker than the published bound exp(1.96 × 10^19) of Kim and Nguyen. The value, sign, and any narrow window remain undetermined here. This project uses the two comparator configurations listed in its README. |
| [opinion-grid](opinion-grid/) | The discrete Deffuant–Weisbuch opinion chain on a finite grid, `p(t+1) = p(t)·B(p(t), ε)` with the transition matrix of J. Lorenz (arXiv:0806.1587), converges to a fixed point from every initial distribution, for every number of classes and every whole-number bound of confidence. | Proves a conjecture stated by Lorenz in 2007 and 2008. Convergence also follows by a short telescoping argument from the pairwise decrement of `Σ 2^k p_k` in Lorenz's proof of Theorem 3.4.2 of his 2007 dissertation and of Theorem 4 of his 2008 paper; the proof here uses the second moment instead and gives explicit `ℓ¹` bounds. No earlier explicit proof of the convergence was located; the search and its limits are described in the project. |
| [selkov-runaway](selkov-runaway/) | The five-variable Selkov model of glycolysis has solutions whose substrate concentration grows without bound, whenever the rate constants and the total enzyme are positive, the cooperativity `γ` is a whole number at least 2, and `k₁v₁ < k₋₃(k₋₁ + k₂)`. | A conditional affirmative answer, under the sufficient condition stated, to a question stated as open by Brechmann and Rendall (J. Math. Biol. 82 (2021)), who proved unbounded solutions for the two-variable reductions. No earlier proof of these five-variable results was located; the search and its limits are described in the project. |

## Checking a project

Requires [elan](https://github.com/leanprover/elan). Each project pins its own toolchain and
Mathlib version.

```sh
cd opinion-grid         # or selkov-runaway, or mertens-disproof
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
```

The last command asks Lean which axioms each theorem listed in the project's `Axioms.lean`
depends on (the list contains every theorem stated in a comparator configuration) and fails
unless they are among `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean's
classical mathematics. A successful check prints one `AXIOMS <name>:` line per listed theorem,
in order, each followed by the axioms that theorem uses (separated by spaces; none for a theorem
that uses no axiom), and then an `OK:` summary. It is a quick reading of a project you have built yourself; it runs
inside the project and is not a defence against a project made to deceive it. The only `sorry` in
the repository are the statements in the `Challenge.lean` files, which are proved in the
`Solution.lean` files; there is no `native_decide` and no added axiom.

Lean's comparator is the check to rely on. In a sandbox it rebuilds `Challenge` and `Solution`,
checks that each stated theorem, and every declaration its statement uses, is the same in both,
and has the kernel check the proofs again:

```sh
lake comparator --config comparator.json
```

It needs `bwrap`. `opinion-grid` and `selkov-runaway` each have this one configuration;
`mertens-disproof` has two, `comparator-disproof.json` and `comparator-located-bound.json`.
That project also takes far longer to build and check (about 44 minutes for `lake build` on
64 logical CPUs); its README gives the details.

## How this was made

The proofs were found and formalised with AI systems working under the author's direction, and
are checked by the Lean kernel. The author takes responsibility for the statements, the proofs and
how they are described here. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](LICENSE). The papers in the `paper/` directories are
released under CC BY 4.0.

To cite this work, use [CITATION.cff](CITATION.cff). Each project records its provenance, sources
and the role of AI systems in its own `formalization.yaml`.
