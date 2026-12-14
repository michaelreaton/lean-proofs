# Minimum 3-connected pentagulations of an n-gon

The minimum number of inner pentagons in a 3-connected pentagulation of an n-gon is n + 14 for
every n ≥ 13. For every n ≥ 19 there are exactly six such minimum pentagulations up to
isomorphism of plane maps, with reflections allowed. Their six graphs are pairwise
non-isomorphic. Lean checks both results for spherical rotation systems.

Lean 4 verifies, without computer search, that every spherical rotation system encoding a
3-connected pentagulation of an n-gon with n ≥ 13 has at least n + 14 pentagons; with the
verified strip construction this gives Pg(n) = n + 14 for n ≥ 13. The lower bound uses only finite
checks on the five positions of a pentagon. It extends ideas of Kabenyuk (arXiv:2412.09161v1, §3,
Lemmas 3.7–3.10) with a new spoke-word argument for the cases of degree excess two and three;
Kabenyuk's paper states the bound for all n ≥ 13 but proves it, by plantri computation, only for
n = 13.

Lean proves (on the three standard axioms) that for every n ≥ 19 there are exactly six
3-connected pentagulations of the n-gon with the minimum number n + 14 of pentagons, up to
isomorphism of plane maps with reflections allowed, and that their six graphs are pairwise
non-isomorphic, so the count is also six up to graph isomorphism. An independent computer
enumeration gives 10, 11, 9, 8, 7, 7 classes for n = 13, …, 18 and confirms six for
n = 19, …, 22.

A five-page paper on these results is in [paper/pentagulations.pdf](paper/pentagulations.pdf).

## The problem

M. Kabenyuk, *Minimal pentagulations of n-gons*, arXiv:2412.09161v1 (December 2024), calls a
connected plane graph a pentagulation of an n-gon when one face, the marked face, is bounded by
an n-cycle and all other faces are pentagons. Write Pg(n) for the least number of inner faces of
a simple 3-connected pentagulation of an n-gon; 3-connectivity requires more than three vertices
and connectivity after deleting any two or fewer. Questions 8.1 and 8.2 of the paper ask for
Pg(n) for n ≥ 13 and single out n = 13. For n ≤ 12 the paper determines Pg(n) and, in its
Theorem 1.4, the number of minimum pentagulations up to graph isomorphism.
[arXiv:2412.09161v1](https://arxiv.org/abs/2412.09161v1)

## What is proved here

A pentagulation is modelled as a spherical rotation system. `SphereMap n p v` has the darts of
the marked n-face and of `p` pentagons, an edge reversal and tails in `Fin v`; it is simple, its
faces are simple cycles, each vertex is one rotation orbit, and Euler's relation for the sphere
holds. `ThreeConnected` asks for more than three vertices and connectivity after deleting any
set of at most two, and `Admits n p` for `n ≥ 3` and such a map with 3-connected graph. So `p`
counts the pentagons other than the marked face.

**Theorem** (`Hand.isLeast_add_fourteen`). For every `n ≥ 13`, `n + 14` is the least `p` with
`Admits n p`. The lower bound is `Hand.add_fourteen_le`, and the construction is
`admits_add_fourteen`.

`PentMap n p` packages one map with its 3-connectivity. `Isomorphic` is isomorphism of maps with
reflections allowed: a bijection of darts that commutes with reversal and either preserves every
vertex rotation or reverses every one. `GraphIsomorphic` asks only for an isomorphism of the
simple graphs.

**Theorem** (`Six.six_theorem`). For every `n ≥ 19` there are six maps with `n + 14` pentagons
that are pairwise non-isomorphic and such that every map with `n + 14` pentagons is isomorphic to
one of them.

**Theorem** (`Six.six_graphs_theorem`). For every `n ≥ 19` the same holds with the six graphs
pairwise non-isomorphic, so there are also exactly six up to graph isomorphism.

`Six.audit_count` and `Six.audit_graph_count` state the two counts again with `PentMap`,
`Isomorphic` and `Classifies` written out in terms of the sphere maps and the permutations of
their darts.

**What is not proved.** The counts for n ≤ 18, and hence that 19 is the least n from which the
count is six, are computer enumerations outside Lean; there is a seventh class at n = 18. The
passage between rotation systems and plane drawings is a classical fact outside Lean, and so is
Whitney's theorem that a 3-connected planar graph has only one embedding in the sphere up to
reflection; Whitney's theorem is not used by the graph count, which is proved directly. The
count of six allows reflections. The number of classes up to orientation-preserving isomorphism
is outside the results here. Only the lower bound is free of computer search: the 3-connectivity
of the construction is checked by finite computation, and the classification of the ends in the
six-map count uses a finite search, both checked by the Lean kernel. No priority is claimed
beyond what was not found in the literature searched.

## What is known elsewhere

Theorem 1.2 of Kabenyuk's paper states Pg(n) ≥ n + 14 for all n ≥ 13 and attributes it to its
Theorems 4.1, 5.5 and 6.2. Theorem 4.1 gives n + 10 for n ≠ 5; the plantri enumeration of
Theorem 5.5 excludes n + 10 only at n = 3, 7 and 9 ≤ n ≤ 13, and Theorem 6.2 excludes n + 12 only
at n = 13. As far as can be seen these give Pg(13) ≥ 27, and only Pg(n) ≥ n + 10 for n ≥ 14. For
n ≥ 13 the paper's upper bound (Theorem 1.3) is 2n + k + ℓ for n = 5k + 3ℓ with 0 ≤ ℓ ≤ 4: 29 and
32 at n = 13 and 14, against 27 and 28 here. The dual disk, its degree count and the division into
disks with and without a chord extend Kabenyuk's §3 (Lemmas 3.4 and 3.7–3.10, Remark 3.9), where
the dual disk is a triangulation; the spoke word, its separation property and the two counts that
follow are new as far as was found.

A construction settling n = 13 was posted on 18 November 2026 as an unrefereed AI-generated answer
in a public repository, and is credited with that case.
[lueluelue2006, chatgpt-pro-math-playground, commit 6ff96b7](https://github.com/lueluelue2006/chatgpt-pro-math-playground/blob/6ff96b75f70494b62f0187d6c5d622d8bf1a0fdc/pro-math-44-pentagulation-13-gon/solution.md)

No earlier matching construction or complete proof of the lower bound for all n ≥ 14, no earlier
count of the minimum pentagulations for n ≥ 13, and no earlier proof-assistant formalisation of
these results was found. The search for the minimum, on 12 December 2026, included arXiv,
citation indexes, Zenodo, related patch literature, public proof repositories, question sites and
Bing; it did not reach MathSciNet, Google Scholar, Semantic Scholar, most other web engines,
global code search, portions of larger repositories or recent Lean discussions. The search for
counts included arXiv, Semantic Scholar citations, OEIS and GitHub repositories; OpenAlex was
rate-limited.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[Pentagulation/](Pentagulation/) ([comparator.json](comparator.json)). A reader who wants to know
what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `Pentagulation.Hand.Statement.isLeast_add_fourteen` | `Pentagulation.Hand.isLeast_add_fourteen` | For `n ≥ 13` the least number of pentagons is `n + 14`. |
| `Pentagulation.Hand.Statement.add_fourteen_le` | `Pentagulation.Hand.add_fourteen_le` | The lower bound, without computer search. |
| `Pentagulation.Statement.admits_add_fourteen` | `Pentagulation.admits_add_fourteen` | The construction with `n + 14` pentagons for every `n ≥ 13`. |
| `Pentagulation.Six.Statement.six_theorem` | `Pentagulation.Six.six_theorem` | Exactly six maps with `n + 14` pentagons for `n ≥ 19`, reflections allowed. |
| `Pentagulation.Six.Statement.six_graphs_theorem` | `Pentagulation.Six.six_graphs_theorem` | The six have pairwise non-isomorphic graphs. |
| `Pentagulation.Six.Statement.audit_count` | `Pentagulation.Six.audit_count` | `six_theorem` with the definitions written out. |
| `Pentagulation.Six.Statement.audit_graph_count` | `Pentagulation.Six.audit_graph_count` | `six_graphs_theorem` with the definitions written out. |

The library contains the 130 modules imported by these theorems. It includes the shared disk and
profile definitions and the peeling search used for the ends of the six-map classification. The
search-free lower bound uses the disk geometry and does not depend on the peeling search or on the
certificates of the earlier lower-bound proof, which are absent from this library.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd pentagulations
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Three library
files print the axioms of their main theorems while they are built. Lake also notes, for each
file, that Mathlib is designed for use with Lean's module system; the files here are ordinary
Lean files, and this does not affect the build or the checks. The axiom check covers the seven
statements and their library proofs; they use `propext`, `Classical.choice` and `Quot.sound`
only. The finite checks use `decide` and `decide +kernel`; there is no `native_decide` and no
added axiom. `lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

*The construction* (`admits_add_fourteen`). A piece is a 3-connected map with a cubic socket
vertex whose faces have lengths n, 3 and 4. Joining two pieces at their sockets by three edges
turns the small faces into pentagons; the result stays simple, plane and 3-connected. A fixed left
cap, a strip of triangular prisms and one of two right caps give n + 14 pentagons for every
n ≥ 13.

*The lower bound* (`Hand.add_fourteen_le`). Counting darts and Euler's relation give
p = n + 6 + 2Δ with Δ = Σ (deg v − 3). If p < n + 14 then Δ ≤ 3. Opening the dual at the marked
face gives a disk with at most twelve interior vertices whose rim passes through the pentagons
that touch the n-gon. In a disk without a chord, the spokes from the rim to the interior, read in
rim order, form a word in which two spokes with equal or adjacent heads separate the labels
between them; counting gives at most 24 spokes and so at most twelve rim vertices. In a disk with
a chord the two end pieces each need six interior vertices, and their rims add up to at most
twelve. Both contradict n ≥ 13.

*Exactly six* (`Six.cover`, `Six.six_theorem`). At p = n + 14 and n ≥ 19 the opened disk has a
chord, and its pieces form a chain: an alternating strip of triangles between two ends. A finite
search, checked by the kernel, shows that each end is one of three types, and their rim words
force the disk up to isomorphism, so there are at most six classes. Three cap families give six
explicit maps; two degree counts, which a graph isomorphism preserves because it carries the
boundary to the boundary (`Graph.preserves`), tell their graphs apart.

## How this was made

The arguments and constructions were found, and the proofs written and formalised, by AI systems
working under the author's direction. The author takes responsibility for the statements, the
proofs and how they are described here. No human specialist has refereed this work. Corrections
are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
