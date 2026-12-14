# The limiting cubic imbalance of Latin rectangles

For each fixed positive row count k, the minimum imbalance of a k × n Latin rectangle divided by n³
converges as n → ∞ to a constant C_k with 1/12 ≤ C_k ≤ 2. Convergence for two rows is due to Li
and Ganesh, whose upper bounds for C_k grow with k and are smaller than 2 for k ≤ 288, and the lower
bound is due to Valiyaparampil. We give an effective proof of convergence for every k, with a
finite variational formula and explicit two-sided error bounds, and the upper bound 2, which is
independent of k. The proofs are formalised in Lean 4.

The lower constant 1/12, the median-cut argument and a Lean proof of them are Troy
Valiyaparampil's, released on 1 December 2026; the development here re-proves that inequality and
claims no priority for it.

A four-page paper on this result is in [paper/latin.pdf](paper/latin.pdf).

## The problem

Z. Li and V. Ganesh, *How Unbalanced Must a Latin Rectangle Be?*, arXiv:2611.06003v1. Let
1 ≤ k ≤ n. In a k × n Latin rectangle L each row is a permutation of the same n symbols and no
column repeats a symbol. With c_i(u) the column of symbol u in row i, numbering from zero, their §2
puts d(u, v) = Σ_i |c_i(u) − c_i(v)|, t = k(n + 1)/3 and I(L) = Σ_{u<v} |d(u, v) − t|. Write
B(k, n) for the least imbalance. Their Theorem 5, Proposition 6 and Remark 7 bound the lower and
upper limits of B(k, n)/n³ at fixed k, Proposition 10 proves that the limit exists for k = 2, and
the first sentence of Problem (4) of their §10 asks for the order in k of these constants.
[arXiv:2611.06003v1](https://arxiv.org/abs/2611.06003v1)

## What is proved here

`LatinRect k n` stores, for each row `i`, the permutation `col i` sending a symbol to its column;
`dist`, `target` and `imbalance` are d, t and I, and `B k n` is the infimum of the imbalance over
the finite type of `k × n` Latin rectangles, attained when `k ≤ n`. A template of width m is a
k-tuple p of permutations of [m] = {0, …, m − 1}. It can put the same symbol in the same column
in more than one row. With P_i(x) = (p_i(x) + 1/2)/m and independent uniform
symbols X, Y of [m] (X = Y allowed), `energy p` is E(p) = ½ 𝔼 |Σ_i |P_i(X) − P_i(Y)| − k/3|, and
`coefficient k` is the infimum of E(p) + k/(2m) over all templates of all widths m ≥ 1.

**Theorem** (`LatinImbalanceFull.main`). For every fixed k ≥ 1, the limit
C_k = lim_{n→∞} B(k, n)/n³ exists, it equals `coefficient k`, and C_k ≥ 1/12; the lower constant
1/12 is Valiyaparampil's. Li and Ganesh proved existence for k = 2 (Proposition 10); our proof for
general k is effective and formalized in Lean. For all n ≥ k,

  C_k − 5k/(6n) ≤ B(k, n)/n³ ≤ C_k + k/(2√n) + 2k²/n,

and C_k is the infimum over m ≥ 1 and k-tuples p of permutations of [m] of E(p) + k/(2m). We
found no earlier explicit rate in the sources searched. Here the rate refers to the two-sided
estimate for every fixed k; Proposition 10 of Li and Ganesh already gives a lower error of order
1/n for two rows.

**Theorem** (`LatinImbalanceFull.refinement`). The limits satisfy C_{a+b} ≤ C_a + C_b for
a, b ≥ 1, C_k ≤ (2/3)Φ(k) with Φ(k) = k⁻² Σ_{0≤s<k} gcd(s, k)², and C_k ≤ 2 for every k ≥ 1.
Together with Li and Ganesh's C_k ≤ min(k/3, D_k), this gives C_k ≤ min(2, k/3, D_k); we found no
earlier bound uniform in k in the sources searched. Here D_k ≤ √k/(6√2) is the constant of their
Proposition 6, and the constant 2 is the smallest of the three only for k > 288. Further,
B(k, n) ≤ (9/2)n³ for n ≥ k² and B(k, n) ≤ 6n³ for 3n ≥ 2k²; these improve on the elementary bound
B(k, n) ≤ kn³/3 for k ≥ 14 and k ≥ 19 respectively. For k ≤ c√n the same bounds give
B(k, n) ≤ (2 + c/2 + 2c²)n³.

**Theorem** (`LatinImbalanceFull.repair`). Any k-tuple of permutations of [n], k ≤ n, can be
changed into the rows of a k × n Latin rectangle while moving every entry by at most 2(k − 1)
columns; k − 1 can be necessary. The bound is non-trivial only for k ≤ n/2, since n − 1 is
automatic; k − 1 is necessary when all the rows are equal.

So the first sentence of §10(4), the order in k of the cubic constants, has the answer Θ(1):
1/12 ≤ C_k ≤ 2 (the earlier construction below already gave this order with 6 in place of 2,
but not the existence of the limit). The exact dependence on k is not determined. Li and Ganesh prove convergence for k = 2 (Proposition 10) by a compactness
argument that extends to fixed k; we give an effective proof for every fixed k ≥ 1, with explicit
error bounds, and a finite variational formula for the limit.

The base library also proves, by an earlier construction of ours, B(k, n) ≤ 6n³ for
n ≥ k(k⁵ + k) (`LatinImbalance.upperBoundStatement`), and, in `LatinImbalance.main`, the finite
bounds and 1/12 ≤ liminf B(k, n)/n³ ≤ limsup B(k, n)/n³ ≤ 6 without the existence of the limit.
`LatinImbalance.lowerBoundStatement` re-proves Valiyaparampil's finite inequality
12I(L) ≥ n³ − n − 2kn(n + 1) for every rectangle with 1 ≤ k ≤ n. `ofRows_entry` and `eq_ofRows`
relate the stored inverse permutations to arrays of symbols, `imb3_eq` identifies the integer score
`imb3F` with 3I, and `fig1_imbalance`, `r49_imbalance` and `r711_imbalance` check the scores 56,
160/3 and 84 of the 3 × 9, 4 × 9 and 7 × 11 rectangles of Li and Ganesh (Figure 1 and Appendix A).
`B_two_three` computes B(2, 3) = 4/3.

**What is not proved.** No priority is claimed for the lower bound or its formalisation. The
statement `LimitStatement` that `LatinImbalanceFull.main` proves also contains the bounds
C_k ≤ 6 and B(k, n) ≤ (17/2)n³ for n ≥ k²; they are superseded by `RefinementStatement` and are
not claims of this project. `coefficient k` is not identified with a minimum over k-dimensional
permutons; for k = 2 it equals Li and Ganesh's minimum only through convergence. Nothing is
claimed about convergence when k grows with n.

**Open.** The exact values of C_k for k ≥ 2 (even C_2 ∈ [1047949/9600000, 256/2187], Valiyaparampil), the
true order of the error terms, and the passage from cubic order at fixed k to quadratic order at
squares (the second sentence of Li and Ganesh's §10(4)) remain open. We do not know whether C_k is
monotone in k or whether it converges as k → ∞. For one row, C_1 = ∫₀¹ (1 − x)|x − 1/3| dx = 8/81.

## What is known elsewhere

On 1 December 2026 Troy Valiyaparampil released, with a Lean proof, the median-cut bound
12I(L) ≥ n³ − n − 2kn(n + 1) and its asymptotic form with the constant 1/12 (Project Lemma,
release latin-rectangle-imbalance-v1.0.0). Ma and Zhang used the signed-cut identity earlier to
study perfect balance. For two rows Li and Ganesh prove convergence, and Valiyaparampil gives the
sharper interval 1047949/9600000 ≤ lim B(2, n)/n³ ≤ 256/2187 (release
two-row-latin-imbalance-v3.0.2).
[Valiyaparampil, lower bound](https://github.com/troytsv/project-lemma/releases/tag/latin-rectangle-imbalance-v1.0.0)
[Ma and Zhang (doi:10.5281/zenodo.24637833)](https://doi.org/10.5281/zenodo.24637833)
[Valiyaparampil, two rows](https://github.com/troytsv/project-lemma/releases/tag/two-row-latin-imbalance-v3.0.2)

On 13 December 2026 the seven Latin imbalance releases among 77 Project Lemma releases were
rechecked; the latest two-row release was v3.0.2. Only v1 of Li and Ganesh was found on arXiv.
arXiv titles, OpenAlex citations, GitHub issues and Zenodo records were also checked; related
results concerned finite sizes and perfect balance. The review of the extension did not run
GitHub code search or GitLab global issue and merge-request search, which required
authentication, did not search Codeberg, grep.app, Sourcegraph, Semantic Scholar or the public
EDGE-Public repository, and made no non-English searches. The searches were keyed to Li and
Ganesh and its topic; they did not include MathSciNet, zbMATH or Google Scholar, and the
literature on Latin hypercube designs was sampled only by keyword queries.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[LatinImbalance/](LatinImbalance/) ([comparator.json](comparator.json)). A reader who wants to know
what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `LatinImbalanceFull.Statement.main` | `LatinImbalanceFull.main` | `LimitStatement`: convergence of B(k, n)/n³ to `coefficient k` ≥ 1/12, with the two error bounds. |
| `LatinImbalanceFull.Statement.refinement` | `LatinImbalanceFull.refinement` | `RefinementStatement`: subadditivity, (2/3)Φ(k), 2, and the bounds (9/2)n³ and 6n³. |
| `LatinImbalanceFull.Statement.repair` | `LatinImbalanceFull.repair` | `RepairStatement`: repair with displacement at most 2(k − 1). |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd latin-imbalance
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
three statements, their library proofs and the base theorems named above; they use `propext`,
`Classical.choice` and `Quot.sound` only. The finite computations use `decide` or
`decide +kernel`; there is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

A template allows repeated symbols in a column. For a Latin rectangle L of width n, its column maps
form a template c with I(L)/n³ ≤ E(c) ≤ I(L)/n³ + k/(3n), which gives the lower error bound. For the
upper one, draw n symbols independently from a template, rank each row (ties broken by the
symbol), and repair the ranked rows into a Latin rectangle with the repair lemma; the repair
maximises Σ_i Σ_x r_i(x)c_i(x), and an exchange that would increase it must be blocked by another
row, which can block at most two partners. Averaging the sampling and ranking errors gives
B(k, n)/n³ ≤ E(p) + k/(2m) + k/(2√n) + 2k²/n, and taking the infimum proves convergence and the
formula.

Stacking optimal rectangles with a and b rows as one template gives subadditivity. A folded
order of the residues, the Williams transformation for odd widths, gives a template whose energy
is computed through a folding identity for T(z) = 2 min(z, m − z) and the exact sum of a quadratic
along an arithmetic progression modulo m; its error is weighted by squared gcds, which gives
C_k ≤ (2/3)Φ(k). Averaging Φ over divisors shows that some split a + (k − a) has
Φ(a) + Φ(k − a) ≤ 3, and subadditivity gives C_k ≤ 2. The finite bounds (9/2)n³ and 6n³ follow
from the error terms at the two widths.

## How this was made

The construction was found, and the proofs developed and formalised, by AI systems working under
the author's direction. Each part of the formalisation was reviewed by an AI system from a
provider other than that of the system that wrote it. The author takes responsibility for the
statements, the proofs and how they are described here. No human specialist has refereed this
work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
