import Mathlib

/-!
# Forty-two points that disjoint unit disks cannot cover: statement

Source: S. Bundo and T. Nakai, *Improved Bounds for Two Unit Disk Covering Problems*,
arXiv:2612.13642v1, Section 2: "We use open disks throughout: B(p, r) = {x ∈ ℝ² : ‖x − p‖ < r}.
A finite set X ⊂ ℝ² can be covered by pairwise disjoint unit disks if there are finitely many
pairwise disjoint open unit disks whose union contains X. [...] Let σ be the largest n such that
every n-point set can be covered by pairwise disjoint unit disks."  Their Theorem 1 (a 43-point
set) gives σ ≤ 42.

This file only states.  `P` is an explicit list of 42 points with coordinates in thousandths.

* `NoSeparatedAssignment`: every assignment of centres to the 42 points whose distinct values are
  at least 2 apart leaves some point at distance more than 1 from its centre.
* `NotCoverableOpen`: no family (any index type, finite or not) of pairwise disjoint open unit
  disks covers the 42 points.
* `NotCoverableClosed`: no family of closed unit disks with pairwise disjoint interiors covers
  them (a strengthening of the open statement).
* `Coverable` is the source's definition (finitely many pairwise disjoint open unit disks, the
  family given by its set of centres), and `SigmaAtMost41` / `SigmaSSupAtMost41` say σ ≤ 41 in
  the two usual readings of "largest n".
* `PositiveControl`: the same points with the last one removed *are* coverable, so the
  definitions are not vacuous for this configuration.
-/

namespace DiskCover

open Metric

/-- The Euclidean plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The 42 points, as integer pairs in units of 1/1000. -/
def pts : Fin 42 → ℤ × ℤ := ![
    (-958, -322), (-974, -18), (-970, 273), (-767, -262), (-745, 2), (-764, 259),
    (-527, -247), (-507, -2), (-512, 251), (-267, -245), (-257, -2), (-265, 242),
    (-4, -250), (-4, 3), (-5, 250), (247, -249), (250, 0), (250, 247),
    (507, -243), (503, 0), (509, 244), (759, -248), (761, -3), (754, 248),
    (1010, -244), (1015, 4), (1008, 250), (-834, 549), (-688, -508), (-644, 500),
    (-383, -481), (-397, 496), (-126, -486), (-126, 486), (126, -496), (124, 493),
    (380, -487), (378, 487), (640, -492), (639, 498), (866, -490), (865, 488)]

/-- The 42 points in the plane. -/
noncomputable def P (i : Fin 42) : E :=
  !₂[((pts i).1 : ℝ) / 1000, ((pts i).2 : ℝ) / 1000]

/-- Main statement: every centre assignment whose distinct values are at least 2 apart leaves
some point at distance more than 1 from its centre. -/
def NoSeparatedAssignment : Prop :=
  ∀ f : Fin 42 → E, (∀ i j, f i ≠ f j → 2 ≤ dist (f i) (f j)) → ∃ i, 1 < dist (P i) (f i)

/-- No family of pairwise disjoint open unit disks, over any index type, covers the points. -/
def NotCoverableOpen.{u} : Prop :=
  ∀ (ι : Type u) (c : ι → E), Pairwise (fun a b => Disjoint (ball (c a) 1) (ball (c b) 1)) →
    ¬ Set.range P ⊆ ⋃ a, ball (c a) 1

/-- No family of closed unit disks with pairwise disjoint interiors, over any index type,
covers the points. -/
def NotCoverableClosed.{u} : Prop :=
  ∀ (ι : Type u) (c : ι → E),
    Pairwise (fun a b => Disjoint (interior (closedBall (c a) 1))
      (interior (closedBall (c b) 1))) →
    ¬ Set.range P ⊆ ⋃ a, closedBall (c a) 1

/-- The source's notion: finitely many pairwise disjoint open unit disks whose union contains
`X` (a family of disks is given by its set of centres). -/
def Coverable (X : Set E) : Prop :=
  ∃ C : Finset E, (C : Set E).Pairwise (fun c d => Disjoint (ball c 1) (ball d 1)) ∧
    X ⊆ ⋃ c ∈ C, ball c 1

/-- σ ≤ 41: every `n` such that all `n`-point sets are coverable is at most 41. -/
def SigmaAtMost41 : Prop :=
  ∀ n : ℕ, (∀ X : Finset E, X.card = n → Coverable (X : Set E)) → n ≤ 41

/-- σ ≤ 41 with σ defined as the supremum of the same set of `n`. -/
def SigmaSSupAtMost41 : Prop :=
  sSup {n : ℕ | ∀ X : Finset E, X.card = n → Coverable (X : Set E)} ≤ 41

/-- Positive control: removing the last point makes the set coverable. -/
def PositiveControl : Prop :=
  Coverable (Set.range P \ {P 41})

end DiskCover
