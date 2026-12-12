import Mathlib

/-!
# Unilluminable rooms on the tiling `T` with any number of posts: the statement

Source: J. C. F. de Winter and G. W. Tokarsky, *Unilluminable rooms: minimal examples,
classifications and exceptions*, arXiv:2611.13226v1 (9 November 2026).  Section 10, question 2:

> With at most four posts, a room on T with two sources has at least 16 sides (Theorem 4.3).
> Do more posts lower this number, and what is the least number of sides with any number of
> posts?

This file imports only Mathlib.  It contains

* the combinatorial model of §2.2 and §4.2 on which the proof works (tiles, A/B/C-points,
  rooms with posts, sources, corners), with a clause-by-clause map to the paper below;
* the paper's own geometric notions in `ℝ²` (`Tile.region`, `region`, `IsSimpleClosedPolygon`,
  `IsGeomCorner`) and the geometric form of the question (`geomSideCounts` for at least two
  sources, `geomSideCountsTwo` for exactly two);
* five *bridge* propositions (`BridgeInRoom`, `BridgeInterior`, `BridgeConnected`,
  `BridgeSimple`, `BridgeCorners`) that state, as precise claims, that the combinatorial
  notions agree with the geometric ones.  This file only states them.  They are proved in
  `UnilluminableRoomsBridge*.lean` (`bridgeInRoom`, `bridgeInterior`, `bridgeConnected`,
  `bridgeSimple`, `bridgeCorners`), and the geometric answers `geom_isLeast` and
  `geom_isLeast_two` in `UnilluminableRooms/UnilluminableRoomsGeom.lean` follow with no hypotheses.

Nothing here is about light.  A *source* is by definition an interior A-point; that two sources
of a room on `T` cannot illuminate each other is the paper's Lemma 2.2 and is not formalised.

## Clause-by-clause map

* §2.2: "each unit square `[i,i+1]×[j,j+1]` is cut into two isosceles right triangles by its
  diagonal through `(i,j)` if `i+j` is even, and by its other diagonal if `i+j` is odd":
  `Tile`, `Tile.verts` (the triangle with vertex set `t.verts`; `Tile.region` is its convex hull).
* "A-point: both coordinates even; B-point: both odd; C-point otherwise": `IsAPoint`; a
  "B- or C-point" is `¬ IsAPoint p`.
* §4.2 "a union `R` of tiles of `T`": a finite set `R : Finset Tile` (a room is compact).
* "with connected interior": `TilesConnected R` (bridge `BridgeConnected`).
* "whose boundary is a simple closed polygon": `BoundaryIsSimpleCycle R`: the edges lying in
  exactly one tile of `R` (`IsBdryEdge`) are exactly the consecutive pairs of a cyclic sequence
  of at least three distinct lattice points (bridge `BridgeSimple`).
* "`k` interior B- or C-points of `R`, the posts, such that every other B- and C-point of `R` is a
  corner": `IsPostSet R P` with `P.card = k`; a lattice point of `R` is `InRoom R p` (bridge
  `BridgeInRoom`); an interior lattice point is `IsInteriorPt R p`, all tiles at `p` lie in `R`
  (bridge `BridgeInterior`).
* §2.1 "a corner of `R` is a boundary point near which the boundary is not a straight segment":
  `IsCorner R p`, a boundary lattice point whose two boundary edges are not opposite (bridge
  `BridgeCorners`; corners of a union of tiles are lattice points).
* §2.1 "a side is a maximal straight segment of the boundary.  When the boundary consists of
  disjoint simple polygons, the number `N` of sides equals the number of corners"; §4 "a post adds
  no sides": `numSides R = {p | IsCorner R p}.encard`.
* "the sources are the interior A-points": `IsSource R p`.
* Question 2, "a room on `T` with two sources ... the least number of sides with any number of
  posts": `IsLeast sideCountsTwo 10` (exactly two sources) and `IsLeast sideCounts 10` (at least
  two sources, the reading of Theorem 4.3).  "Do more posts lower this number": yes; the witness
  has eleven posts and ten sides (`UnilluminableRooms.ten_mem_sideCountsWithPosts_eleven`), and
  no number of posts gives fewer (`UnilluminableRooms.ten_le_sideCountsWithPosts`).
-/

namespace UnilluminableRooms

/-- Lattice points `(x, y) ∈ ℤ²`. -/
abbrev Pt := ℤ × ℤ

/-- An A-point: both coordinates even (§2.2). -/
def IsAPoint (p : Pt) : Prop := Even p.1 ∧ Even p.2

instance (p : Pt) : Decidable (IsAPoint p) := by unfold IsAPoint; infer_instance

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

/-! ### The combinatorial model -/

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

/-- A room on `T` (§4.2, without the posts): a nonempty finite union of tiles with connected
interior whose boundary is a simple closed polygon. -/
def IsRoomOnT (R : Finset Tile) : Prop :=
  R.Nonempty ∧ TilesConnected R ∧ BoundaryIsSimpleCycle R

/-- `P` is a set of posts for `R` (§4.2): interior B- or C-points of `R` such that every other
B- or C-point of `R` is a corner. -/
def IsPostSet (R : Finset Tile) (P : Finset Pt) : Prop :=
  (∀ p ∈ P, ¬ IsAPoint p ∧ IsInteriorPt R p) ∧
    ∀ p : Pt, ¬ IsAPoint p → InRoom R p → p ∉ P → IsCorner R p

/-- The sources are the interior A-points (§4.2). -/
def IsSource (R : Finset Tile) (p : Pt) : Prop := IsAPoint p ∧ IsInteriorPt R p

/-- The number of sides, i.e. of corners (§2.1, §4: a post adds no sides). -/
noncomputable def numSides (R : Finset Tile) : ℕ∞ := {p : Pt | IsCorner R p}.encard

/-- Side numbers of rooms on `T` with some set of posts and at least two sources. -/
def sideCounts : Set ℕ :=
  {N | ∃ (R : Finset Tile) (P : Finset Pt), IsRoomOnT R ∧ IsPostSet R P ∧
    (∃ s₁ s₂ : Pt, s₁ ≠ s₂ ∧ IsSource R s₁ ∧ IsSource R s₂) ∧ numSides R = N}

/-- Side numbers of rooms on `T` with some set of posts and exactly two sources. -/
def sideCountsTwo : Set ℕ :=
  {N | ∃ (R : Finset Tile) (P : Finset Pt), IsRoomOnT R ∧ IsPostSet R P ∧
    {s : Pt | IsSource R s}.encard = 2 ∧ numSides R = N}

/-- Side numbers of rooms on `T` with exactly `k` posts and at least two sources
(Theorem 4.3 is about `k ≤ 4`). -/
def sideCountsWithPosts (k : ℕ) : Set ℕ :=
  {N | ∃ (R : Finset Tile) (P : Finset Pt), IsRoomOnT R ∧ IsPostSet R P ∧ P.card = k ∧
    (∃ s₁ s₂ : Pt, s₁ ≠ s₂ ∧ IsSource R s₁ ∧ IsSource R s₂) ∧ numSides R = N}

/-! ### The paper's geometric notions in `ℝ²` -/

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

/-- The same question for rooms with *exactly* two sources. -/
def geomSideCountsTwo : Set ℕ :=
  {N | ∃ (R : Finset Tile) (P : Finset Pt), R.Nonempty ∧ IsConnected (interior (region R)) ∧
    IsSimpleClosedPolygon (frontier (region R)) ∧
    (∀ p ∈ P, ¬ IsAPoint p ∧ toR p ∈ interior (region R)) ∧
    (∀ p : Pt, ¬ IsAPoint p → toR p ∈ region R → p ∉ P →
      IsGeomCorner (frontier (region R)) (toR p)) ∧
    {s : Pt | IsAPoint s ∧ toR s ∈ interior (region R)}.encard = 2 ∧
    {x | IsGeomCorner (frontier (region R)) x}.encard = N}

/-! ### Bridges between the two (stated here; proved in `UnilluminableRoomsBridge*.lean`) -/

/-- A lattice point lies in the union of the tiles iff it is a vertex of one of them. -/
def BridgeInRoom : Prop := ∀ (R : Finset Tile) (p : Pt), toR p ∈ region R ↔ InRoom R p

/-- A lattice point is interior to the union iff every tile at it belongs to `R`. -/
def BridgeInterior : Prop :=
  ∀ (R : Finset Tile) (p : Pt), toR p ∈ interior (region R) ↔ IsInteriorPt R p

/-- The interior of a nonempty union of tiles is connected iff the tiles are edge-connected. -/
def BridgeConnected : Prop :=
  ∀ R : Finset Tile, R.Nonempty → (IsConnected (interior (region R)) ↔ TilesConnected R)

/-- For a nonempty edge-connected union of tiles, the boundary is a simple closed polygon iff
the boundary edges form one simple cycle. -/
def BridgeSimple : Prop :=
  ∀ R : Finset Tile, R.Nonempty → TilesConnected R →
    (IsSimpleClosedPolygon (frontier (region R)) ↔ BoundaryIsSimpleCycle R)

/-- For a room, the geometric corners of the boundary are the lattice points `IsCorner`. -/
def BridgeCorners : Prop :=
  ∀ R : Finset Tile, IsRoomOnT R →
    {x | IsGeomCorner (frontier (region R)) x} = toR '' {p | IsCorner R p}

end UnilluminableRooms
