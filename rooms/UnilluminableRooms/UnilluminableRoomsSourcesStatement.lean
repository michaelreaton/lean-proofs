import Mathlib
import UnilluminableRooms.UnilluminableRoomsStatement

/-!
# Hole-free lattice rooms on `T` with `n` sources: the statement

Source: J. C. F. de Winter and G. W. Tokarsky, *Unilluminable rooms: minimal examples,
classifications and exceptions*, arXiv:2611.13226v1 (9 November 2026).  Section 10, question 3:

> Theorems 3.1, 5.1 and 6.5 show that hole-free lattice rooms on T with n = 1, 2 and 3 sources
> have at least 12n sides, and the pinwheel and the snakes of Proposition 6.4 have exactly 12n
> sides.  Is 12n the least number for every n?

This file imports only Mathlib and `UnilluminableRooms/UnilluminableRoomsStatement.lean`, whose model of tiles,
rooms, corners and sources it reuses (see the clause map there).  It adds

* `sideCountsSources n`: the side numbers of hole-free lattice rooms on `T` with exactly `n`
  sources, in the combinatorial model;
* `geomSideCountsSources n`: the same set in the paper's own geometric terms in `ℝ²`.

The lower bound `12 * n ≤ N` for every `N` in either set, for every `n`, is proved in
`UnilluminableRooms/UnilluminableRoomsSources.lean` (`twelve_mul_le_of_mem_sideCountsSources`,
`twelve_mul_le_of_mem_geomSideCountsSources`); the two sets are equal by the five proved bridges
(`geomSideCountsSources_eq`).  That `12 * n` is the least element for every `n ≥ 1`
(`isLeast_sideCountsSources`, `isLeast_geomSideCountsSources`) is proved in
`UnilluminableRooms/UnilluminableRoomsSourcesLeast.lean`.

## Clause-by-clause map (§2 and §6 of the paper)

* §2.2 "the tiling `T`", "A-, B-, C-points": `Tile`, `Tile.verts`, `IsAPoint`, as in
  `UnilluminableRooms/UnilluminableRoomsStatement.lean`.
* §2.1 "a room is a compact set `R` in the plane with connected interior whose boundary is a
  finite union of segments"; Definition 2.1 "a lattice room on `T` is a room that is a union of
  tiles of `T`": a nonempty `R : Finset Tile` with `TilesConnected R` (bridge
  `BridgeConnected`).
* "hole-free": the paper's boundary "consists of pairwise disjoint simple closed polygons: the
  outer boundary, and the boundaries of the holes"; hole-free means there is only the outer
  one, so the boundary is one simple closed polygon: `BoundaryIsSimpleCycle R` (bridge
  `BridgeSimple`).  Together these three clauses are `IsRoomOnT R`.
* Definition 2.1 "the corner condition: every B-point and every C-point of `R` is a corner of
  `R`": `IsPostSet R ∅`, i.e. the posts condition of §4.2 with no posts, which says exactly that
  every lattice point of `R` that is not an A-point is a corner (bridges `BridgeInRoom`,
  `BridgeCorners`).
* "The sources of `R` are the A-points in its interior": `IsSource R s` (bridge
  `BridgeInterior`).  "With `n` sources" means exactly `n` of them:
  `{s | IsSource R s}.encard = n`.  (Since every lattice room has finitely many lattice points,
  this is the same as a finite set of `n` sources; `n = 0` is allowed, where the bound is empty.)
* §2.1 "the number `N` of sides equals the number of corners": `numSides R = N`.
* §6, Proposition 6.4 and Theorem 6.5, and §10 question 3, "Is 12n the least number for every
  n?": the lower bound `∀ N ∈ sideCountsSources n, 12 * n ≤ N`, and in geometric form
  `∀ N ∈ geomSideCountsSources n, 12 * n ≤ N`; with the pinwheel of Theorem 3.1 (`n = 1`) and
  the straight snakes `Γₙ` of Proposition 6.4 and Appendix B.1 (`n ≥ 2`), the least element:
  `IsLeast (sideCountsSources n) (12 * n)` for `0 < n`.

Nothing here is about light: that sources are invisible is the paper's Corollary 2.3 and is not
formalised.
-/

namespace UnilluminableRooms

/-- Side numbers of hole-free lattice rooms on `T` with exactly `n` sources. -/
def sideCountsSources (n : ℕ) : Set ℕ :=
  {N | ∃ R : Finset Tile, IsRoomOnT R ∧ IsPostSet R ∅ ∧
    {s : Pt | IsSource R s}.encard = n ∧ numSides R = N}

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
