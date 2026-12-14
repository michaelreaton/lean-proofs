# Binary rank of powers of adjacency matrices: a first failure at any prescribed power

For every integer m ≥ 2 there is a finite simple graph whose adjacency matrix A satisfies
br(A^{⊗k}) = br(A)^k for all k < m and br(A^{⊗k}) < br(A)^k for all k ≥ m, where br is the
binary rank (partition number of the ones). This is proved in Lean 4 with Mathlib on the
standard axioms.

Let M_n be the vertex–edge incidence matrix of K_n with an all-ones row added (Watson's matrix is
M_4). Then br(M_n^{⊗k}) = (n+1)^k whenever n ≥ 2(2^k+5^k)+2, and
br(M_n^{⊗k} ⊗ (M_n^{⊗k})ᵀ) = (n+1)^{2k} whenever n ≥ 2(4·6^k+1+(1+9^k)·9^k). Since
br(M_n^{⊗n}) < (n+1)^n, the least power at which binary rank of M_n fails to be multiplicative
tends to infinity with n.

Moreover, for every m ≥ 2, D and N ≥ 1 there are two twin-free simple graphs on the same vertex
set, in which every two vertices have a common neighbour (in all direct powers). They have the
same number of edges and equal binary ranks of all direct powers below m, and at most a 1/N
fraction of either graph's edges is absent from the other. One graph's binary rank is multiplicative in every power; the other's
falls below it at every power k ≥ m by more than D^k, and eventually by a factor 2^{⌊k/b⌋}.

Failure at m = 2, even for simple graphs, was already known (Poindexter 2026, Thm 6). We found no
earlier examples with m ≥ 3 in the sources searched.

A four-page paper, *When does binary rank stop being multiplicative under Kronecker powers?*,
covers these results together with the project `watson`; it is in
[paper/binaryrank.pdf](paper/binaryrank.pdf).

## The problem

The binary rank `br(A)` of a 0/1 matrix `A` is the least number of all-ones rectangles that
partition its ones. Always `br(A ⊗ B) ≤ br(A) br(B)`. T. Watson (*Nonnegative rank vs. binary
rank*, arXiv:1603.07779) asked whether binary rank is multiplicative under Kronecker products and
conjectured `br(M_4^{⊗k}) = 5^k`. Shitov and Poindexter showed in 2026 that it is not
multiplicative, at the square; Obuchi disproved the conjecture for large `k`. Obuchi's Corollary 7
gives an eventual saving below the number of rows raised to the power k for powers of the
augmented incidence matrix of every finite loopless multigraph. For the complete-incidence
matrices used here, that is an eventual failure of multiplicativity once the base rank equals the
row count. This leaves the question at which power the first failure can occur. For a
graph, the matrix here is its whole symmetric adjacency matrix, and a rectangle is an ordered
pair of vertex sets, with no condition pairing it with its transpose.
[Watson (arXiv:1603.07779)](https://arxiv.org/abs/1603.07779)

## What is proved here

`binaryRank A` is the binary rank of the support `A : R → C → Prop`, and `power A k` the `k`-fold
Kronecker power, with rows and columns indexed by `k`-tuples. For a simple graph `G` the matrix is
`G.Adj`, and its Kronecker powers are the adjacency matrices of the direct powers of `G`.

**Theorem** (`graph_spectrum`). For every `m ≥ 2` there is a finite simple graph `G` with
distinct neighbourhoods, in which every two vertices have a common neighbour, such that
`binaryRank (power G.Adj k) = binaryRank G.Adj ^ k` for every `k < m` and
`binaryRank (power G.Adj k) < binaryRank G.Adj ^ k` for every `k ≥ m`.

**Theorem** (`matched_graphs`). For every `m ≥ 2`, `D` and `N` there are two simple graphs `G` and
`H` on the same finite vertex set with the properties of the third paragraph above:
`close N G.Adj H.Adj` is the overlap condition. For N ≥ 1, at most a 1/N fraction of the edges of
the first graph is absent from the second. For N = 0, the overlap condition is vacuous. The factor `2^t` holds at every power `k ≥ b t` for some `b > 0`.

The library also proves the two lower bounds of the second paragraph (`Delay.full_rank` and
`Delay.Mixed.exact_rank`) and the theorem for 0/1 matrices that are not required to be symmetric
(`Delay.prescribed_failure`). The eventual failure for `M_n` comes from `Watson.Edges.drop`, which
is part of the library here and of the [watson](../watson/) project.

**What is not proved.** No explicit or small example is given: the smallest graph from this proof
has more than 10^70 vertices for m = 2 and more than 10^208 for m = 3, and its size depends on an
index that is not evaluated. Nothing is said about Watson's own matrix, its cube or its first
failure. The gap `D^k` is not a large relative gap; it comes from scaling by `3^{(D+1)k}`. The
binary rank here partitions the ordered ones of the whole symmetric matrix; nothing is claimed
about the biclique partition number of the graph in the Graham–Pollak sense, nor about Boolean
rank or rank over GF(2). The thresholds on `n` in the two lower bounds are far from sharp.

## What is known elsewhere

Binary rank was shown not to be multiplicative by Shitov (2026) and by Poindexter (2026). Theorem 6
of Poindexter gives a symmetric matrix `S = [[0, A], [Aᵀ, 0]]` with `br(S) = 10` and
`br(S ⊗ S) = 96`, the adjacency matrix of a simple bipartite graph, so a first failure at the
square, also for a symmetric matrix and for a simple graph, was already public. Obuchi (Zenodo,
November 2026, Corollary 7) gives an eventual saving below the number of rows raised to the power
k for powers of the incidence matrix of every finite loopless multigraph with an all-ones line
added (a column in Obuchi's orientation, where the count is the number of columns; a row here).
For the complete-incidence matrices used here, that is an eventual failure of multiplicativity
once the base rank equals the row count, so the eventual failure for `M_n` is not new; here it
is proved in Lean by `Watson.Edges.drop`. Nishida (arXiv:2612.00585v1) determines
`br(M_4 ⊗ M_4) = 25` by a computer proof.

The independent reviews searched arXiv, Zenodo, Crossref and GitHub repositories and issues,
including public agent repositories. All four GitHub organisation queries completed (10, 1, 182
and 283 results, every title screened); three of four OpenAlex queries and four of eleven
Semantic Scholar keyword queries were answered. None of them found a prescribed first failure.
No full-text search of commits, forks or unindexed papers was made. As far as was found, the first failures at `m ≥ 3` and the two lower
bounds are new; no other priority claim is made.
[Poindexter (Zenodo)](https://doi.org/10.5281/zenodo.21669565)
[Obuchi (Zenodo)](https://doi.org/10.5281/zenodo.24586599)
[Nishida (arXiv:2612.00585v1)](https://arxiv.org/abs/2612.00585v1)

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [Watson/](Watson/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `Watson.Delay.Statement.graph_spectrum` | `Watson.Delay.graph_spectrum` | For every `m ≥ 2` a finite simple graph whose binary rank is multiplicative exactly below the power `m`. |
| `Watson.Delay.Pair.Statement.matched_graphs` | `Watson.Delay.Pair.matched_graphs` | Two matched graphs, one multiplicative at every power, the other failing from the power `m` on. |

A restatement of the first result that uses only Mathlib's notions, with the binary rank written
out, was checked by the independent review; it is not part of the library and is not stated here.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd binary-rank-delay
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
two statements and their library proofs; they use `propext`, `Classical.choice` and `Quot.sound`
only. There is no `native_decide` and no added axiom. `lake comparator --config comparator.json`
accepted the solution, ending with `Your solution is okay!`.

## How the proof goes

*Full rank of `M_n^{⊗k}` for large `n`* (`full_rank`). In a partition of `M_n^{⊗k}`, a row is a
word over the vertices and a wildcard. A row lying in few rectangles owns a rectangle containing
only erasures of it, which needs one letter outside the rectangles in its way, hence `n` large; the
remaining incidences are charged to rectangles that are not owned, and counting gives
`(n+1)^k` rectangles. Real rank and fooling sets give only `n^k` and less, so this step is needed.

*The mixed bound* (`Mixed.exact_rank`). The symmetric lift of `M_n` is `M_n ⊗ M_nᵀ` up to
permutation, and its powers are the mixed products. The proof samples grids inside each block and
reduces to the same kind of counting.

*Regrouping* (`block`, `prescribed_failure`). Let `d` be the least power at which `M_n` fails; the
mixed bound gives `d > m²` and `Edges.drop` gives `d ≤ n`. With `b = ⌊d/m⌋ + 1` one has
`(m − 1) b < d ≤ m b`, so the `b`-th power of `M_n` first fails at exactly `m`, and failure
persists by submultiplicativity. A product with the triangle turns the symmetric lift into the
adjacency matrix of a simple graph (`graph_spectrum`).

*Matched graphs.* Moving two ones of `M_n` gives a matrix with a fooling set as large as its row
count, so its binary rank is multiplicative at every power; the two graphs are built from the two
matrices in the same way, and the `D^k` and `2^t` clauses follow by scaling and submultiplicativity.

## How this was made

The construction was found, and the proofs written and formalised, by AI systems working under
the author's direction. The author takes responsibility for the statements, the proofs and how
they are described here. No human specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
