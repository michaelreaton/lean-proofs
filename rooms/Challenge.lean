import Mathlib

/-!
# Side counts and assembly graphs on the de Winter–Tokarsky tiling: statements

J. C. F. de Winter and G. W. Tokarsky, *Unilluminable rooms: minimal examples, classifications
and exceptions*, arXiv:2611.13226v1, §10, questions 2 and 3.  The tiling `T` cuts each integer
unit square by the diagonal whose endpoints have even coordinate sum; A-points are the lattice
points with both coordinates even.  `isLeast_geomSideCountsSources`: without posts, the least
number of sides of a hole-free lattice room on `T` with exactly `n ≥ 1` sources is `12 n`.
`geom_isLeast`: with any number of posts and at least two sources it is `10`.  These two are
stated for polygons and lattice points in `ℝ²`.  In the combinatorial tile model of assemblies
(Definition 6.1): `treeClassification`, `graphNecessity`, `squareFreeOccurs` and
`ladderDoesNotOccur`.  No assertion about the path of a light ray is formalised.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace UnilluminableRooms

/-- Lattice points `(x, y) ∈ ℤ²`. -/
abbrev Pt := ℤ × ℤ

/-- An A-point: both coordinates even (§2.2). -/
def IsAPoint (p : Pt) : Prop := Even p.1 ∧ Even p.2

/-- A tile of `T`: the lower (`upper = false`) or upper (`upper = true`) of the two triangles into
which the unit square `[i,i+1]×[j,j+1]` is cut (§2.2).  "Lower" is the triangle below the
diagonal along the vertical line `x = i + 1/2`. -/
structure Tile where
  i : ℤ
  j : ℤ
  upper : Bool
  deriving DecidableEq

/-- The three vertices of a tile.  If `i + j` is even the diagonal joins `(i,j)` and
`(i+1,j+1)`; otherwise it joins `(i+1,j)` and `(i,j+1)` (§2.2). -/
def Tile.verts (t : Tile) : Finset Pt :=
  if Even (t.i + t.j) then
    (if t.upper then {(t.i, t.j), (t.i, t.j + 1), (t.i + 1, t.j + 1)}
     else {(t.i, t.j), (t.i + 1, t.j), (t.i + 1, t.j + 1)})
  else
    (if t.upper then {(t.i + 1, t.j), (t.i + 1, t.j + 1), (t.i, t.j + 1)}
     else {(t.i, t.j), (t.i + 1, t.j), (t.i, t.j + 1)})

/-- `p` is a lattice point of the union of the tiles in `R`. -/
def InRoom (R : Finset Tile) (p : Pt) : Prop := ∃ t ∈ R, p ∈ t.verts

/-- `p` is an interior lattice point of the union: every tile of `T` at `p` lies in `R`. -/
def IsInteriorPt (R : Finset Tile) (p : Pt) : Prop := ∀ t : Tile, p ∈ t.verts → t ∈ R

/-- `{p, q}` is an edge of the boundary: exactly one tile of `R` has both `p` and `q` as
vertices (two distinct vertices of a tile span an edge of it). -/
def IsBdryEdge (R : Finset Tile) (p q : Pt) : Prop :=
  p ≠ q ∧ ∃! t : Tile, t ∈ R ∧ p ∈ t.verts ∧ q ∈ t.verts

/-- Two distinct tiles share an edge. -/
def TileAdj (t u : Tile) : Prop :=
  t ≠ u ∧ ∃ p q : Pt, p ≠ q ∧ p ∈ t.verts ∧ q ∈ t.verts ∧ p ∈ u.verts ∧ q ∈ u.verts

/-- Any two tiles of `R` are joined by a chain of tiles of `R`, consecutive ones sharing an edge. -/
def TilesConnected (R : Finset Tile) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b) t u

/-- The boundary edges are exactly the consecutive pairs of a cyclic sequence of `n + 3 ≥ 3`
distinct lattice points. -/
def BoundaryIsSimpleCycle (R : Finset Tile) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 3) → Pt), Function.Injective v ∧
    ∀ p q : Pt, IsBdryEdge R p q ↔ ∃ i, (v i = p ∧ v (i + 1) = q) ∨ (v i = q ∧ v (i + 1) = p)

/-- A corner: a boundary lattice point at which the boundary does not continue straight. -/
def IsCorner (R : Finset Tile) (p : Pt) : Prop :=
  (∃ q, IsBdryEdge R p q) ∧ ¬ ∃ w : Pt, IsBdryEdge R p (p + w) ∧ IsBdryEdge R p (p - w)

/-- The sources are the interior A-points (§4.2). -/
def IsSource (R : Finset Tile) (p : Pt) : Prop := IsAPoint p ∧ IsInteriorPt R p

/-- A lattice point as a point of `ℝ²`. -/
def toR (p : Pt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The closed triangle of a tile. -/
def Tile.region (t : Tile) : Set (ℝ × ℝ) := convexHull ℝ (toR '' (t.verts : Set Pt))

/-- The union of the tiles of `R`. -/
def region (R : Finset Tile) : Set (ℝ × ℝ) := ⋃ t ∈ R, t.region

/-- `S` is a simple closed polygon: the union of the segments `w i w (i+1)` of a cyclic sequence of
at least three distinct points, two segments meeting only in a common endpoint of consecutive
segments. -/
def IsSimpleClosedPolygon (S : Set (ℝ × ℝ)) : Prop :=
  ∃ (n : ℕ) (w : Fin (n + 3) → ℝ × ℝ), Function.Injective w ∧
    S = (⋃ i, segment ℝ (w i) (w (i + 1))) ∧
    ∀ i k : Fin (n + 3), i ≠ k →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w k) (w (k + 1)) ⊆
        ({w (i + 1), w (k + 1)} : Set (ℝ × ℝ)) ∩ {w i, w k}

/-- §2.1: `x` is a corner of a boundary `S`: a point of `S` near which `S` is not a straight
segment. -/
def IsGeomCorner (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  x ∈ S ∧ ¬ ∃ ε > 0, ∃ a b : ℝ × ℝ, x ∈ openSegment ℝ a b ∧
    S ∩ Metric.ball x ε = segment ℝ a b ∩ Metric.ball x ε

/-- The question in the paper's own geometric terms: side numbers (numbers of corners) of rooms
on `T` with posts and at least two sources. -/
def geomSideCounts : Set ℕ :=
  {N | ∃ (R : Finset Tile) (P : Finset Pt), R.Nonempty ∧ IsConnected (interior (region R)) ∧
    IsSimpleClosedPolygon (frontier (region R)) ∧
    (∀ p ∈ P, ¬ IsAPoint p ∧ toR p ∈ interior (region R)) ∧
    (∀ p : Pt, ¬ IsAPoint p → toR p ∈ region R → p ∉ P →
      IsGeomCorner (frontier (region R)) (toR p)) ∧
    (∃ s₁ s₂ : Pt, s₁ ≠ s₂ ∧ IsAPoint s₁ ∧ toR s₁ ∈ interior (region R) ∧
      IsAPoint s₂ ∧ toR s₂ ∈ interior (region R)) ∧
    {x | IsGeomCorner (frontier (region R)) x}.encard = N}

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The same set in the paper's geometric terms: `R` is a nonempty union of tiles of `T` with
connected interior whose boundary is one simple closed polygon, every lattice point of `R` that
is not an A-point is a corner of the boundary, exactly `n` A-points lie in the interior, and the
boundary has `N` corners. -/
def geomSideCountsSources (n : ℕ) : Set ℕ :=
  {N | ∃ R : Finset Tile, R.Nonempty ∧ IsConnected (interior (region R)) ∧
    IsSimpleClosedPolygon (frontier (region R)) ∧
    (∀ p : Pt, ¬ IsAPoint p → toR p ∈ region R → IsGeomCorner (frontier (region R)) (toR p)) ∧
    {s : Pt | IsAPoint s ∧ toR s ∈ interior (region R)}.encard = n ∧
    {x | IsGeomCorner (frontier (region R)) x}.encard = N}

end UnilluminableRooms

namespace UnilluminableRooms.Assembly

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- A B-point: both coordinates odd (§2.2). -/
def IsBPoint (p : Pt) : Prop := Odd p.1 ∧ Odd p.2

/-- A C-point: neither an A-point nor a B-point (§2.2). -/
def IsCPoint (p : Pt) : Prop := ¬ IsAPoint p ∧ ¬ IsBPoint p

/-- The four C-points adjacent to an A-point `s`: `(x+1,y)`, `(x,y+1)`, `(x-1,y)`, `(x,y-1)`. -/
def cNbr (s : Pt) : Fin 4 → Pt := ![s + (1, 0), s + (0, 1), s - (1, 0), s - (0, 1)]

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

end UnilluminableRooms.Assembly

namespace UnilluminableRooms.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The same in the paper's geometric terms. -/
theorem isLeast_geomSideCountsSources {n : ℕ} (hn : 0 < n) :
    IsLeast (geomSideCountsSources n) (12 * n) := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The least number of sides of a geometric room on the triangle tiling with at
least two sources and any number of posts is ten. -/
theorem geom_isLeast : IsLeast geomSideCounts 10 := by
  sorry

end UnilluminableRooms.Statement

namespace UnilluminableRooms.Assembly.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- (a) A finite tree is a graph of an assembly iff it is an induced subgraph of the grid. -/
theorem treeClassification : TreeClassification := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Necessity: the graph of an assembly is connected and an induced subgraph of the grid. -/
theorem graphNecessity : GraphNecessity := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- (c), first half: every finite nonempty connected induced subgraph of the grid without a
unit square is a graph of an assembly. -/
theorem squareFreeOccurs : SquareFreeOccurs := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- (c), second half: the `2 × 3` grid is not a graph of an assembly. -/
theorem ladderDoesNotOccur : LadderDoesNotOccur := by
  sorry

end UnilluminableRooms.Assembly.Statement
