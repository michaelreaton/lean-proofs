import UnilluminableRooms.UnilluminableRoomsAssemblyPieces

/-!
# Graphs of assemblies: the local certificate

For every residue `r ∈ [0,3]²` (a lattice point `4g + r` relative to the grid position `g`),
both parity classes `π`, and every square-free set `S` of grid positions in the window
`windowL r` (all `u` with `4u` within distance `4` of `r`), the fan of the construction at `r`
has `0` or `2` boundary edges, every B- and C-point of the construction is a corner, an A-point
is interior iff it is the source `(0,0)` with `(0,0) ∈ S`, and an A-point is flat iff it is the
midpoint of a grid edge of `S`.  One kernel evaluation checks all of them (`cert_ok`).
-/

namespace UnilluminableRooms
namespace Assembly

/-- The occupancy pattern at an even-sum point, from `memTest`. -/
def lbP (π : Bool) (occ : Pt → Bool) (r : Pt) (k : Fin 8) : Bool := memTest π occ (secP r k)

/-- The occupancy pattern at a C-point, from `memTest`. -/
def lbC (π : Bool) (occ : Pt → Bool) (r : Pt) (k : Fin 4) : Bool := memTest π occ (secC r k)

/-- The point `r` is the midpoint of a grid edge from `(0,0)`. -/
def flatSpec (occ : Pt → Bool) (r : Pt) : Bool :=
  (r == (2, 0) && occ (0, 0) && occ (1, 0)) || (r == (0, 2) && occ (0, 0) && occ (0, 1))

/-- All local requirements at `r`. -/
def localOK (π : Bool) (occ : Pt → Bool) (r : Pt) : Bool :=
  if (r.1 + r.2) % 2 = 0 then
    (ntrP (lbP π occ r) == 0 || ntrP (lbP π occ r) == 2) &&
    (if r.1 % 2 = 0 then
      ((List.finRange 8).all (lbP π occ r) == (r == (0, 0) && occ (0, 0))) &&
      ((ntrP (lbP π occ r) != 0 && !cornerP (lbP π occ r)) == flatSpec occ r)
    else (!(List.finRange 8).any (lbP π occ r) || cornerP (lbP π occ r)))
  else
    (ntrC (lbC π occ r) == 0 || ntrC (lbC π occ r) == 2) &&
    (!(List.finRange 4).any (lbC π occ r) || cornerC (lbC π occ r))

/-- Grid coordinates `u` with `|4u - z| ≤ 4`, for `z ∈ [0,3]`. -/
def rng (z : ℤ) : List ℤ := if z = 0 then [-1, 0, 1] else [0, 1]

/-- The window of grid positions for the residue `r`. -/
def windowL (r : Pt) : List Pt := (rng r.1).flatMap fun a => (rng r.2).map fun b => (a, b)

/-- No unit square in `S`. -/
def sqFreeL (S : List Pt) : Bool :=
  S.all fun g => !(S.contains (g + (1, 0)) && S.contains (g + (0, 1)) && S.contains (g + (1, 1)))

/-- The residues `[0,3]²`. -/
def residues : List Pt :=
  [0, 1, 2, 3].flatMap fun (a : ℤ) => [0, 1, 2, 3].map fun (b : ℤ) => (a, b)

/-- The certificate. -/
def cert : Bool :=
  residues.all fun r => [false, true].all fun π =>
    (windowL r).sublists.all fun S => !sqFreeL S || localOK π (fun u => S.contains u) r

theorem cert_ok : cert = true := by decide +kernel

end Assembly
end UnilluminableRooms
