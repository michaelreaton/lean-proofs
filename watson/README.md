# A 609-rectangle partition for the fourth power of Watson's matrix

The fourth Kronecker power of Watson's 5×6 matrix M (Conjecture 1 of arXiv:1603.07779) has binary
rank at most 609 < 625 = 5⁴, by an explicit partition into 609 all-ones rectangles. Consequently
br(M^⊗k) ≤ 609·5^(k−4) < 5^k for every k ≥ 4, so Watson's conjecture fails at every k ≥ 4.
Previously it was known to fail from k = 27 on (Nishida), after Obuchi's k ≥ 33. Together with
br(M) = 5 (Watson) and br(M⊗M) = 25 (Nishida, computer proof), the least failing k is 3 or 4. The
construction refines Obuchi's parity-check construction by letting the parity depend on the column
and treating the one-wildcard layer separately. Checked in Lean 4 / Mathlib on the standard
axioms. No earlier statement of a failure below k = 27 was found.

A four-page paper, *When does binary rank stop being multiplicative under Kronecker powers?*,
covers this result together with the project `binary-rank-delay`; it is in
[paper/binaryrank.pdf](paper/binaryrank.pdf).

## The problem

The binary rank `br(A)` of a 0/1 matrix `A` is the least number of all-ones rectangles that
partition its ones. T. Watson, *Nonnegative rank vs. binary rank* (arXiv:1603.07779), proves in
Theorem 2(2) that the 5 × 6 matrix `M` whose columns are all the columns with a 1 in the bottom row
and two 1's among the top four rows has `br(M) = 5`, and states as Conjecture 1 (page 10 of the
arXiv PDF) that `br(M^⊗k) = 5^k` for all `k`; `br(M^⊗k) ≤ 5^k` always holds.
[Watson (arXiv:1603.07779)](https://arxiv.org/abs/1603.07779)

## What is proved here

`watson` is `M` with its rows and columns in the paper's order; `power A k` is the `k`-fold
Kronecker power, with rows and columns indexed by `k`-tuples, which is the usual Kronecker power
up to the same reordering of rows and columns. Empty rectangles are allowed. Each 1-entry belongs
to a unique rectangle, so nonempty rectangles cannot be repeated.

**Theorem** (`watson_partition`, `watson_four`). The ones of `M^⊗4` are partitioned by at most
609 all-ones rectangles, so `br(M^⊗4) ≤ 609`.

**Theorem** (`watson_drop`). For every `k ≥ 4`, `br(M^⊗k) ≤ 609 · 5^(k−4) < 5^k`.

**Theorem** (`Edges.paired_bound`). For the incidence matrix of any loopless multigraph on `n`
vertices with an extra all-ones row, and every `m`, the `2m`-th Kronecker power has a partition
into at most `((n+1)^(2m) − 2m · n^(2m−1)) + (n^(2m) − n^m)` rectangles. For `M` (the complete graph
on four vertices) and `m = 2` this is 609; for `m = 3` it gives 5⁶ − 6·4⁵ + 4⁶ − 4³ = 13,513 for the
sixth power, fewer than 609·5² = 15,225. That specialisation is not a separate Lean theorem.

**Theorem** (`Cube.must_mix`). Every cover of the ones of `M^⊗3` by fewer than 125 all-ones
rectangles, overlaps allowed, has a rectangle containing two rows with different numbers of copies
of the all-ones row.

**What is not proved.** The fourth-power theorem gives an upper bound of 609. The exact rank and
optimality of the 609-rectangle partition remain unresolved here. The cube is not decided:
`Cube.must_mix` is only a necessary condition for a saving there, and a partition that treats the
layers separately cannot beat 125. The equalities `br(M) = 5` (Watson, by hand) and `br(M⊗M) = 25`
(Nishida, a computer proof checked by one checker written for that project) are cited, not
formalised here. The library's layer results are not claims about the whole power: the centered
optimum (`Cover.centered_optimum`) is the optimum of a restricted class of partitions of the
one-wildcard layer, not that layer's binary rank, and `Edges.drop` gives, for every loopless
multigraph on `n` vertices, a saving below the row count `(n+1)^k` from `k = n` on, not a failure of
multiplicativity for every graph.

## What is known elsewhere

Y. Obuchi (Zenodo, concept DOI 10.5281/zenodo.24586599, 27 November 2026) disproved Conjecture 1,
with failure for every `k ≥ 33` and a parity-check construction (Theorem 1 and Lemma 2 there); this
project does not claim the first disproof. N. Nishida (arXiv:2612.00585v1, 1 December 2026)
proved failure from `k = 27` and `br(M⊗M) = 25`, and states that the least failing `k` lies between
3 and 27. The construction here is Obuchi's with two changes: the parity class depends on the
column while each rectangle's set of rows is fixed, which lets 16 words of repeated pairs be
dropped from the one-wildcard layer, and the other layers are covered by single rows.
[Obuchi (Zenodo)](https://doi.org/10.5281/zenodo.24586599)
[Nishida (arXiv:2612.00585v1)](https://arxiv.org/abs/2612.00585v1)

Searches for the independent review (arXiv, Zenodo, Semantic Scholar citations of Watson's paper,
Obuchi's repositories, GitHub repositories, issues and pull requests of public agent repositories,
and web searches) found no earlier statement of a bound below `5^k` for `k < 27`, and nothing at
`k = 3` or `k = 4`. The GitHub REST API and code search, the Lean Zulip archive and a manuscript of
Shitov were not reached. No priority claim is made beyond "as far as we found".

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [Watson/](Watson/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `Watson.Statement.watson_partition` | `Watson.watson_partition` | A partition of `M^⊗4` into at most 609 rectangles. |
| `Watson.Statement.watson_four` | `Watson.watson_four` | `br(M^⊗4) ≤ 609`. |
| `Watson.Statement.watson_drop` | `Watson.watson_drop` | `br(M^⊗k) ≤ 609 · 5^(k−4) < 5^k` for every `k ≥ 4`. |
| `Watson.Edges.Statement.paired_bound` | `Watson.Edges.paired_bound` | The even-power bound for any loopless multigraph. |
| `Watson.Cube.Statement.must_mix` | `Watson.Cube.must_mix` | The necessary condition at the cube. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd watson
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
five statements and their library proofs; they use `propext`, `Classical.choice` and `Quot.sound`
only. Small finite facts are checked by `decide +kernel`; there is no `native_decide` and no added
axiom. `lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

A row of `M^⊗4` is a word of four symbols, each a vertex 1–4 or the wildcard ★ (the bottom row);
a column is a word of four edges of the complete graph on four vertices. Of the 625 rows, the 369
with no wildcard or with at least two are taken as rectangles of one row each. The 256 rows with
exactly one wildcard are the single erasures of the 4⁴ words over the vertices. For each word `v`
that is not of the form `(a, b, a, b)` there is one rectangle: its rows are the four single
erasures of `v`, and its columns are the columns incident to `v` whose endpoint labels have a
parity prescribed by that column. Because the prescribed parity depends on the column, the 16
words of the form `(a, b, a, b)` can all be dropped, and the remaining 240 rectangles partition the
layer exactly. So 369 + 240 = 609. For `k > 4`, each rectangle of the `k`-th power times each row
of `M` gives a rectangle of the next power, which multiplies the bound by 5.

## How this was made

The construction was found, and the proofs written and formalised, by AI systems working under the
author's direction; the proofs are checked by the Lean kernel. The author takes responsibility for
the statements, the proofs and how they are described here. No human specialist has refereed this
work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
