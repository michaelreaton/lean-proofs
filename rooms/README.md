# Side counts and assembly graphs on the de Winter–Tokarsky tiling

We proved in Lean 4 that for every integer n ≥ 1, the least number of sides of a hole-free
lattice room on the tiling T with exactly n sources is 12n, answering the side-count part of §10,
question 3 of de Winter and Tokarsky's arXiv:2611.13226v1. With no bound on the number of posts
and at least two sources the least number of sides is 10, which answers question 2 of §10. In the
combinatorial tile model, Lean proves that every assembly graph is a connected induced subgraph of
the square grid, every finite connected induced grid graph without a unit square is realizable,
and the 2 × 3 grid is unrealizable, giving an if-and-only-if classification for finite trees while
leaving the general classification of graphs containing unit squares open. No assertion about the
path of a light ray is formalised.

A three-page paper on these results is in [paper/rooms.pdf](paper/rooms.pdf).

## The problem

J. C. F. de Winter and G. W. Tokarsky, *Unilluminable rooms: minimal examples, classifications
and exceptions*, arXiv:2611.13226v1 (November 2026), study rooms built from the triangles of a
tiling `T` of the plane. Each integer unit square is cut by the diagonal whose endpoints have even
coordinate sum. A-points are the lattice points with both coordinates even, B-points those with
both odd, and C-points the rest; each closed triangle has one vertex of each kind. A lattice room
(their Definition 2.1) is a union of tiles in which every B- or C-point is a corner, and its
sources are its interior A-points. In §10 they ask (question 2) for the least number of sides of a
room with two sources when any number of posts is allowed, and (question 3) whether `12n` is the
least number of sides of a hole-free lattice room with `n` sources, and which graphs are graphs
of assemblies of modules and connectors (their Definition 6.1).
[arXiv:2611.13226v1](https://arxiv.org/abs/2611.13226v1)

## What is proved here

Throughout the two side-count theorems a room is a nonempty finite union `R` of closed tiles in
`ℝ²` with connected interior whose boundary (`frontier`) is one simple closed polygon; its sides
are counted as the points at which the boundary is not locally a straight segment
(`IsGeomCorner`).

**Theorem 1** (`isLeast_geomSideCountsSources`). For every `n ≥ 1`, the least element of
`geomSideCountsSources n` is `12n`: every lattice point of `R` that is not an A-point is a corner,
exactly `n` A-points lie in the interior, and then the room has at least `12n` sides, with
equality attained.

**Theorem 2** (`geom_isLeast`). The least element of `geomSideCounts` is `10`. Here a set `P` of
posts, interior B- or C-points, is exempt from the corner condition, there is no bound on the
number of posts, and there are at least two sources. The ten-sided witness has exactly two sources
and eleven posts (`sources_card`, `chk_posts_card` and `sides` in
`UnilluminableRooms/UnilluminableRoomsWitness.lean`). The library also derives a corollary for
exactly two sources, `geom_isLeast_two`; it is built with the library but is not one of the
statements in `Challenge.lean`, so the comparator and the axiom check do not cover it.

**Theorem 3**, in the combinatorial tile model of assemblies (holes allowed; the boundary is a
disjoint union of simple cycles of tile edges):

- (a) a finite tree is the graph of an assembly if and only if it admits an injective placement in
  `ℤ²` in which two vertices are adjacent exactly when their Manhattan distance is one
  (`treeClassification`);
- (b) every graph of an assembly is connected and admits such a placement (`graphNecessity`);
- (c) every nonempty finite connected induced subgraph of the grid with no unit square is the
  graph of an assembly (`squareFreeOccurs`);
- (d) the `2 × 3` grid is not the graph of an assembly (`ladderDoesNotOccur`).

**What is not proved.** The optical conclusions of de Winter and Tokarsky (Lemma 2.2 and
Corollary 2.3) are not formalised; in particular a room with absorbing posts gives no answer to
the question about an ordinary polygon with mutually invisible points. In Theorem 2 a post marks a
lattice point and adds no side, so the two minima refer to different classes of rooms, and no
uniqueness of the ten-sided room is claimed. Theorem 3 allows several boundary cycles and uses
tile incidence throughout; no geometric equivalence is proved for that class. The authors' single
square (their Example 6.3) is a positive example outside these formalised statements, and graphs
containing unit squares remain only partially classified. Claims about arbitrary mirror polygons,
rooms with holes in the side-count theorems, or a classification of all minimisers exceed the
result.

## What is known elsewhere

The pinwheel (de Winter and Tokarsky, Theorem 3.1) attains `12n` for one source, and for larger
`n` their straight snakes (Proposition 6.4 and Appendix B.1) do; they proved the minima for one,
two and three sources (Theorems 3.1, 5.1 and 6.5). With at most four posts the minimum for two
sources is 16 (their Theorem 4.3 and Figure 17). In Theorem 1 the issue for general `n` is the
lower bound. Searches on
11 December 2026 found no earlier answer to these questions; they obtained no usable results from
general search engines or global code search, and reached only parts of the citation indexes and
repository hosts. The source authors have not reviewed these results. No priority is claimed.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[UnilluminableRooms/](UnilluminableRooms/) ([comparator.json](comparator.json)). A reader who wants
to know what is claimed needs to read only `Challenge.lean`; the headers of
[UnilluminableRooms/UnilluminableRoomsStatement.lean](UnilluminableRooms/UnilluminableRoomsStatement.lean),
[UnilluminableRooms/UnilluminableRoomsSourcesStatement.lean](UnilluminableRooms/UnilluminableRoomsSourcesStatement.lean)
and
[UnilluminableRooms/UnilluminableRoomsAssemblyStatement.lean](UnilluminableRooms/UnilluminableRoomsAssemblyStatement.lean)
map each definition to the clause of the paper it formalises.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `UnilluminableRooms.Statement.isLeast_geomSideCountsSources` | `UnilluminableRooms.isLeast_geomSideCountsSources` | Theorem 1. |
| `UnilluminableRooms.Statement.geom_isLeast` | `UnilluminableRooms.geom_isLeast` | Theorem 2. |
| `UnilluminableRooms.Assembly.Statement.treeClassification` | `UnilluminableRooms.Assembly.treeClassification` | Theorem 3 (a). |
| `UnilluminableRooms.Assembly.Statement.graphNecessity` | `UnilluminableRooms.Assembly.graphNecessity` | Theorem 3 (b). |
| `UnilluminableRooms.Assembly.Statement.squareFreeOccurs` | `UnilluminableRooms.Assembly.squareFreeOccurs` | Theorem 3 (c). |
| `UnilluminableRooms.Assembly.Statement.ladderDoesNotOccur` | `UnilluminableRooms.Assembly.ladderDoesNotOccur` | Theorem 3 (d). |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd rooms
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports six `sorry` warnings, in `Challenge.lean`, which states the theorems without
proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes, for each file,
that Mathlib is designed for use with Lean's module system; the files here are ordinary Lean files,
and this does not affect the build or the checks. The library build also prints style-linter and
deprecation warnings (unused tactics, renamed lemmas); they do not affect the proofs. With cached
Mathlib, `lake build` took about 12 minutes on a Linux host with 64 logical CPUs, in a job limited
to the time of 12 of them. The axiom check covers the statements and their library proofs; all use
`propext`, `Classical.choice` and `Quot.sound` only. The finite searches are decided inside the
kernel by `decide +kernel`; there is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`; the whole check, from `lake exe cache get` to that verdict, took about 38
minutes on the same host.

## How the proof goes

A finite-tile count alone would leave five geometric claims to prove; Lean proves all five for
every finite tile set meeting their hypotheses (the `UnilluminableRoomsBridge*` files). A lattice
point in a tile is a vertex; a point is interior exactly when the union contains its full fan of
incident tiles; connectivity of the interior is connectivity by shared tile edges; a single simple
polygon is a connected cycle of edges incident to exactly one selected tile; and opposite boundary
directions give a flat point while every other turn gives a corner.

For Theorem 1, at each boundary A-point count the four spokes to neighbouring C-points: `r` with
both adjacent tiles present, `ℓ` with one, `d` of the latter ending at a C-point with three
selected tiles, and `f = 1` at a flat point. The integers `3r + ℓ + 2 − f − 3d` sum to exactly
`N − 12n`, and since the boundary is one simple cycle every negative local case is covered by an
eligible neighbour, so `N ≥ 12n` (`UnilluminableRoomsSources*` files). For Theorem 2, no room in
the class has consecutive flat boundary vertices, so a room with at most nine sides has a boundary
cycle of at most 19 elementary edges; a search with a checked pruning table, decided in the
kernel, excludes them, and the argument never limits the number of posts. For Theorem 3, a
module's lattice points and contact rules force all module centres to agree modulo four, which
gives the grid placement; conversely the placement is scaled by four and the connectors are laid
out by a checkerboard rule, which needs no unit square; and a case check excludes the ladder
(`UnilluminableRoomsAssembly*` files).

## How this was made

The arguments, constructions and Lean proofs were found with AI systems working under the
author's direction, and are checked by the Lean kernel. The author takes responsibility for the
statements, the proofs and how they are described here. No human specialist has refereed this
work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
