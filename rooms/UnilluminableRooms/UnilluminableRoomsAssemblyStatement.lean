import Mathlib
import UnilluminableRooms.UnilluminableRoomsStatement

/-!
# Graphs of assemblies: the statement

Source: J. C. F. de Winter and G. W. Tokarsky, *Unilluminable rooms: minimal examples,
classifications and exceptions*, arXiv:2611.13226v1 (9 November 2026).  Section 10, question 3,
second half:

> Which trees, and which other planar graphs, are graphs of assemblies?

This file imports only Mathlib and `UnilluminableRooms/UnilluminableRoomsStatement.lean`, whose combinatorial model
of the tiling `T` it reuses (`Tile`, `Tile.verts`, `IsAPoint`, `InRoom`, `IsInteriorPt`,
`IsBdryEdge`, `TileAdj`, `TilesConnected`, `IsCorner`, `IsSource`, `BoundaryIsSimpleCycle`,
`IsRoomOnT`; see the clause map there).  It adds rooms with holes, Definition 6.1 (modules,
connectors, assemblies, the graph of an assembly) and the answers as propositions.  The proofs
are in `UnilluminableRoomsAssembly*.lean`.

## Clause-by-clause map

* §2.2 "a B-point if both [coordinates] are odd, and a C-point otherwise": `IsBPoint`,
  `IsCPoint`.  "the four C-points adjacent to an A-point `(x, y)` are `(x ± 1, y)` and
  `(x, y ± 1)`": `cNbr s k`, `k : Fin 4`.
* §2.1 "A room is a compact set `R` in the plane with connected interior whose boundary is a
  finite union of segments.  Except in Section 4, the boundary of a room consists of finitely
  many pairwise disjoint simple closed polygons: the outer boundary, and the boundaries of the
  holes."  For a finite union of tiles (`R : Finset Tile`, compact, boundary made of tile
  edges): `IsRoom R`, i.e. `R` nonempty, `TilesConnected R` (connected interior; the proved
  bridge `bridgeConnected` of `UnilluminableRooms/UnilluminableRoomsBridgeConnected.lean` holds for every finite
  union of tiles) and `BoundaryIsDisjointCycles R`: the boundary edges (`IsBdryEdge`, the tile
  edges lying in exactly one tile of `R`) are exactly the consecutive pairs of finitely many
  cyclic sequences of at least three lattice points, each injective (simple) and any two
  without a common point (pairwise disjoint; polygons made of tile edges can only meet in
  lattice points).  With exactly one sequence this is the hole-free notion
  `BoundaryIsSimpleCycle` of the earlier statement files (`boundaryIsSimpleCycle_iff`, proved in
  `UnilluminableRooms/UnilluminableRoomsAssemblyRoom.lean`, so `IsRoom` with one polygon is `IsRoomOnT`).
* Definition 2.1 "a lattice room on `T` is a room that is a union of tiles of `T`, whose
  boundary consists of pairwise disjoint simple closed polygons, and which satisfies the corner
  condition: every B-point and every C-point of `R` is a corner of `R`": `IsLatticeRoom R`,
  with `CornerCondition R` (this is `IsPostSet R ∅` of the earlier files).  "The sources of `R`
  are the A-points in its interior": `IsSource R p`.  "A lattice point on the boundary that is
  not a corner is flat": `IsFlat R p` (a lattice point of the boundary is an endpoint of a
  boundary edge).
* Definition 6.1 "A module at `s` is the union of the eight tiles of `T` at `s` and, at each of
  the four C-points adjacent to `s`, one of the two tiles there that do not contain `s`":
  `IsModuleAt s M`.  "A connector is the union of three consecutive tiles of `T` at a C-point":
  `IsConnector K` (three tiles at a C-point `c`, the first and second sharing an edge, the second
  and third sharing an edge).
* "An assembly is a room `R` that is the union of `n ≥ 1` modules at distinct points
  `s₁, …, sₙ` and `c ≥ 0` connectors, any two of which have disjoint interiors":
  `IsAssembly R S M C` with the finite set `S` of the points `sᵢ` (nonempty), the module
  `M s` at each `s ∈ S`, the finite set `C` of connectors, `R` the union of all of them
  (`union`), and pairwise disjoint tile sets (two unions of tiles have disjoint interiors iff
  they have no common tile; distinct connectors in `C` are distinct tile sets, and two copies of
  one connector would not have disjoint interiors, so a set of connectors loses nothing).
* "Meets": two unions of tiles with no common tile intersect in the union of their common
  vertices and common edges, so `Meets X Y` (a common lattice point), `MeetsInEdge X Y p q`
  (the common lattice points are exactly the two ends of a tile edge `pq` that is an edge of a
  tile of `X` and of a tile of `Y`: the intersection is that edge) and `MeetsExactlyIn X Y q`
  (the only common point is `q`) are the paper's notions for tile sets without common tiles.
* (i) "each connector `K` meets exactly two modules, in one edge each; these two edges have a
  common endpoint `q_K`, which is an A-point; the two modules meet each other exactly in `q_K`;
  and no other two of the modules and connectors meet": `contact` and `no_other`.
* (ii) "the graph `G` whose vertices are the modules, with one edge for each connector joining
  the two modules it meets, is connected": `connected`.
* (iii) "`R` is a lattice room, its sources are `s₁, …, sₙ`, and its flat points are the points
  `q_K`": `room`, `sources`, `flats` (the point `q_K` of a connector is the point in which its
  two modules meet).
* "`G` is a graph of an assembly" for an abstract graph `G` (§10 asks which trees and planar
  graphs are): `IsGraphOfAssembly G`: there are an assembly, a bijection `φ` from the vertices
  of `G` to the modules and a bijection `ψ` from the edges of `G` to the connectors such that
  the connector of an edge `xy` meets the modules of `x` and `y`.  Since a connector meets
  exactly two modules, this says that the multigraph of the paper is isomorphic to `G`.
* Grid language for the answers: `GridAdj a b` (unit distance in `ℤ²`),
  `HasInducedGridEmbedding G` (an injective map to `ℤ²` with adjacency iff unit distance, i.e.
  `G` is an induced subgraph of the square grid), `gridGraph U` (the induced subgraph of the grid
  on a finite set `U`), `SquareFree U` (no unit square has all four corners in `U`; for an
  induced grid graph this says it has no 4-cycle).

Nothing here is about light.
-/

namespace UnilluminableRooms
namespace Assembly

/-! ### Points of the tiling -/

/-- A B-point: both coordinates odd (§2.2). -/
def IsBPoint (p : Pt) : Prop := Odd p.1 ∧ Odd p.2

/-- A C-point: neither an A-point nor a B-point (§2.2). -/
def IsCPoint (p : Pt) : Prop := ¬ IsAPoint p ∧ ¬ IsBPoint p

/-- The four C-points adjacent to an A-point `s`: `(x+1,y)`, `(x,y+1)`, `(x-1,y)`, `(x,y-1)`. -/
def cNbr (s : Pt) : Fin 4 → Pt := ![s + (1, 0), s + (0, 1), s - (1, 0), s - (0, 1)]

/-! ### Rooms with holes (§2.1, Definition 2.1) -/

/-- The boundary of `R` consists of finitely many pairwise disjoint simple closed polygons: the
boundary edges are exactly the consecutive pairs of `m` cyclic sequences, each of `len i + 3 ≥ 3`
distinct lattice points, no point lying on two of them. -/
def BoundaryIsDisjointCycles (R : Finset Tile) : Prop :=
  ∃ (m : ℕ) (len : Fin m → ℕ) (v : (i : Fin m) → Fin (len i + 3) → Pt),
    (∀ i, Function.Injective (v i)) ∧
    (∀ (i j : Fin m) (a : Fin (len i + 3)) (b : Fin (len j + 3)), i ≠ j → v i a ≠ v j b) ∧
    ∀ p q : Pt, IsBdryEdge R p q ↔
      ∃ (i : Fin m) (k : Fin (len i + 3)),
        (v i k = p ∧ v i (k + 1) = q) ∨ (v i k = q ∧ v i (k + 1) = p)

/-- A room on `T` in the sense of §2.1 (holes allowed): a nonempty finite union of tiles with
connected interior whose boundary consists of pairwise disjoint simple closed polygons. -/
def IsRoom (R : Finset Tile) : Prop :=
  R.Nonempty ∧ TilesConnected R ∧ BoundaryIsDisjointCycles R

/-- The corner condition of Definition 2.1: every B- and C-point of `R` is a corner. -/
def CornerCondition (R : Finset Tile) : Prop :=
  ∀ p : Pt, ¬ IsAPoint p → InRoom R p → IsCorner R p

/-- A lattice room on `T` (Definition 2.1). -/
def IsLatticeRoom (R : Finset Tile) : Prop := IsRoom R ∧ CornerCondition R

/-- A flat point: a lattice point of the boundary that is not a corner (Definition 2.1). -/
def IsFlat (R : Finset Tile) (p : Pt) : Prop := (∃ q, IsBdryEdge R p q) ∧ ¬ IsCorner R p

/-! ### Modules, connectors, assemblies (Definition 6.1) -/

/-- A module at the A-point `s`: the eight tiles at `s` together with, at each of the four
C-points adjacent to `s`, one of the two tiles there that do not contain `s`. -/
def IsModuleAt (s : Pt) (M : Finset Tile) : Prop :=
  IsAPoint s ∧ ∃ w : Fin 4 → Tile, (∀ k, cNbr s k ∈ (w k).verts ∧ s ∉ (w k).verts) ∧
    ∀ t : Tile, t ∈ M ↔ s ∈ t.verts ∨ ∃ k, t = w k

/-- A connector: three consecutive tiles of `T` at a C-point. -/
def IsConnector (K : Finset Tile) : Prop :=
  ∃ c : Pt, IsCPoint c ∧ ∃ t₁ t₂ t₃ : Tile, c ∈ t₁.verts ∧ c ∈ t₂.verts ∧ c ∈ t₃.verts ∧
    TileAdj t₁ t₂ ∧ TileAdj t₂ t₃ ∧ t₁ ≠ t₃ ∧ ∀ t : Tile, t ∈ K ↔ t = t₁ ∨ t = t₂ ∨ t = t₃

/-- Two unions of tiles meet: they have a common point (for unions of tiles of `T`, a common
lattice point). -/
def Meets (X Y : Finset Tile) : Prop := ∃ p : Pt, InRoom X p ∧ InRoom Y p

/-- `X` and `Y` meet exactly in the tile edge `pq`. -/
def MeetsInEdge (X Y : Finset Tile) (p q : Pt) : Prop :=
  p ≠ q ∧ (∀ x : Pt, InRoom X x ∧ InRoom Y x ↔ x = p ∨ x = q) ∧
    (∃ t ∈ X, p ∈ t.verts ∧ q ∈ t.verts) ∧ (∃ t ∈ Y, p ∈ t.verts ∧ q ∈ t.verts)

/-- `X` and `Y` meet exactly in the point `q`. -/
def MeetsExactlyIn (X Y : Finset Tile) (q : Pt) : Prop :=
  ∀ x : Pt, InRoom X x ∧ InRoom Y x ↔ x = q

/-- The connector `K` joins the distinct modules at `a` and `b`. -/
def Joins (M : Pt → Finset Tile) (K : Finset Tile) (a b : Pt) : Prop :=
  a ≠ b ∧ Meets K (M a) ∧ Meets K (M b)

/-- `R` is an assembly with modules `M s` at the points `s ∈ S` and the connectors `K ∈ C`
(Definition 6.1). -/
structure IsAssembly (R : Finset Tile) (S : Finset Pt) (M : Pt → Finset Tile)
    (C : Finset (Finset Tile)) : Prop where
  nonempty : S.Nonempty
  module : ∀ s ∈ S, IsModuleAt s (M s)
  connector : ∀ K ∈ C, IsConnector K
  union : ∀ t : Tile, t ∈ R ↔ (∃ s ∈ S, t ∈ M s) ∨ ∃ K ∈ C, t ∈ K
  disj_mm : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Disjoint (M s) (M s')
  disj_mk : ∀ s ∈ S, ∀ K ∈ C, Disjoint (M s) K
  disj_kk : ∀ K ∈ C, ∀ K' ∈ C, K ≠ K' → Disjoint K K'
  /-- (i) each connector meets exactly two modules, in one edge each, the edges having a common
  endpoint `q`, an A-point, in which the two modules meet exactly. -/
  contact : ∀ K ∈ C, ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ∃ q p₁ p₂ : Pt, IsAPoint q ∧
    MeetsInEdge K (M s₁) q p₁ ∧ MeetsInEdge K (M s₂) q p₂ ∧ MeetsExactlyIn (M s₁) (M s₂) q ∧
    ∀ s ∈ S, Meets K (M s) → s = s₁ ∨ s = s₂
  /-- (i) no other two of the modules and connectors meet: two modules that meet are the two
  modules of a connector, and two connectors do not meet. -/
  no_other_mm : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Meets (M s) (M s') → ∃ K ∈ C, Joins M K s s'
  no_other_kk : ∀ K ∈ C, ∀ K' ∈ C, K ≠ K' → ¬ Meets K K'
  /-- (ii) the graph `G` is connected. -/
  connected : ∀ s ∈ S, ∀ s' ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ K ∈ C, Joins M K a b) s s'
  /-- (iii) `R` is a lattice room, -/
  room : IsLatticeRoom R
  /-- its sources are the points of `S`, -/
  sources : ∀ p : Pt, IsSource R p ↔ p ∈ S
  /-- and its flat points are the points `q_K`. -/
  flats : ∀ p : Pt, IsFlat R p ↔
    ∃ K ∈ C, ∃ s₁ ∈ S, ∃ s₂ ∈ S, Joins M K s₁ s₂ ∧ MeetsExactlyIn (M s₁) (M s₂) p

/-- `G` is a graph of an assembly: some assembly's graph (vertices the modules, one edge for
each connector, joining the two modules it meets) is isomorphic to `G`. -/
def IsGraphOfAssembly {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (R : Finset Tile) (S : Finset Pt) (M : Pt → Finset Tile) (C : Finset (Finset Tile)),
    IsAssembly R S M C ∧ ∃ (φ : V ≃ S) (ψ : G.edgeSet ≃ C),
      ∀ (e : G.edgeSet) (x y : V), e.1 = s(x, y) →
        Meets (ψ e).1 (M (φ x)) ∧ Meets (ψ e).1 (M (φ y))

/-! ### The square grid -/

/-- Unit distance in `ℤ²`. -/
def GridAdj (a b : ℤ × ℤ) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- `G` is an induced subgraph of the square grid. -/
def HasInducedGridEmbedding {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℤ × ℤ, Function.Injective f ∧ ∀ x y, G.Adj x y ↔ GridAdj (f x) (f y)

/-- The induced subgraph of the square grid on a finite set `U`. -/
def gridGraph (U : Finset (ℤ × ℤ)) : SimpleGraph U where
  Adj a b := GridAdj a.1 b.1
  symm := ⟨fun a b h => by
    unfold GridAdj at *; rw [abs_sub_comm b.1.1, abs_sub_comm b.1.2]; exact h⟩
  loopless := ⟨fun a h => by unfold GridAdj at h; simp at h⟩

/-- No unit square of the grid has all four corners in `U`. -/
def SquareFree (U : Finset (ℤ × ℤ)) : Prop :=
  ∀ g : ℤ × ℤ, ¬ (g ∈ U ∧ g + (1, 0) ∈ U ∧ g + (0, 1) ∈ U ∧ g + (1, 1) ∈ U)

/-- The `2 × 3` grid. -/
def ladder : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}

/-! ### The answers, as propositions -/

/-- (a) A finite tree is a graph of an assembly iff it is an induced subgraph of the grid. -/
def TreeClassification : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
    (IsGraphOfAssembly G ↔ HasInducedGridEmbedding G)

/-- Necessity for every graph: a graph of an assembly is connected and an induced subgraph of
the grid. -/
def GraphNecessity : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), IsGraphOfAssembly G → G.Connected ∧ HasInducedGridEmbedding G

/-- (c) Every finite connected induced subgraph of the grid without a unit square is a graph of
an assembly. -/
def SquareFreeOccurs : Prop :=
  ∀ U : Finset (ℤ × ℤ), U.Nonempty → (gridGraph U).Connected → SquareFree U →
    IsGraphOfAssembly (gridGraph U)

/-- (c) The `2 × 3` grid is not a graph of an assembly. -/
def LadderDoesNotOccur : Prop := ¬ IsGraphOfAssembly (gridGraph ladder)

end Assembly
end UnilluminableRooms
