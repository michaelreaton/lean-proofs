import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# A spherical colouring avoiding red triples and blue 21-term progressions: statements

H. C. Leung and C. H. Yip, *Avoiding short progressions in Euclidean Ramsey theory II*
(arXiv:2611.12360v1), Theorem 1.3, prove `Eⁿ ↛ (ℓ₃, αℓ₂₁)` for every positive integer `n` and
every `α > 0` except possibly `α² ∈ {1/4, 1/9, 2/15, 3/4}`.  `nonArrow` settles `α² = 3/4`: in
every dimension there is a red/blue colouring with no red three-term progression of unit spacing
and no blue 21-term progression of spacing `√(3/4)`, for every first point and every step vector.
The colouring is red exactly when `⌊14‖x‖²⌋ mod 65` lies in `{0, …, 13}` (`colour 65 14 14`;
`colour_true_iff`, `avoids`).  `quadratic_hits` is the general certificate theorem behind the
blue half.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace EuclideanRamsey.ErdosQuadraticCover

abbrev Lift := ℕ × ℤ

structure Cell where
  lo : ℚ
  hi : ℚ
  middle : List Lift

def path (c : Cell) : List Lift := (0, 0) :: (c.middle ++ [(0, 1)])

def liftQ (p u b : ℚ) (a : Lift) : ℚ :=
  -u * (a.1 : ℚ)^2 - b * a.1 + p * a.2

def CellOK (p s u : ℚ) (M : ℕ) (c : Cell) : Prop :=
  c.lo ≤ c.hi ∧ (∀ a ∈ path c, a.1 < M) ∧
    (path c).IsChain (fun a b =>
      liftQ p u c.lo b ≤ liftQ p u c.lo a + s ∧
      liftQ p u c.hi b ≤ liftQ p u c.hi a + s)

def Bounds (p : ℚ) : ℚ → List Cell → Prop
  | b, [] => p ≤ b
  | b, c :: cs => c.lo ≤ b ∧ b ≤ c.hi ∧ Bounds p c.hi cs

/-- The half-open real stripe of width s repeated with period p. -/
def Red (p s x : ℝ) : Prop :=
  ∃ z : ℤ, 0 ≤ x - p * z ∧ x - p * z < s

open scoped InnerProductSpace in
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A two-colouring, represented by its red set, avoiding a red unit-spaced
three-term progression and a blue M-term progression of squared spacing q.
Every progression is parameterised by its first point and step vector. -/
def Avoids (red : E → Prop) (q : ℝ) (M : ℕ) : Prop :=
  (∀ x v : E, ‖v‖^2 = 1 → ∃ k : ℕ, k < 3 ∧ ¬ red (x + (k : ℝ) • v)) ∧
  (∀ x v : E, ‖v‖^2 = q → ∃ k : ℕ, k < M ∧ red (x + (k : ℝ) • v))

open scoped InnerProductSpace in
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The spherical colouring, red = true. The scale is the red squared
spacing in the unscaled construction. -/
noncomputable def colour (p s : ℕ) (R : ℝ) (x : E) : Bool :=
  decide (⌊R * ‖x‖^2⌋ % (p : ℤ) < (s : ℤ))

end EuclideanRamsey.ErdosQuadraticCover

namespace EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open ErdosQuadraticCover in
/-- Explicit two-colouring of every finite-dimensional real Euclidean space.
`true` denotes red. Both progressions have positive length and spacing. -/
theorem nonArrow (n : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin n) → Bool,
      (∀ x v, ‖v‖ = 1 → ∃ k : ℕ, k < 3 ∧ c (x + (k : ℝ) • v) = false) ∧
      (∀ x v, ‖v‖ = Real.sqrt (3/4 : ℝ) →
        ∃ k : ℕ, k < 21 ∧ c (x + (k : ℝ) • v) = true) := by
  sorry

open ErdosQuadraticCover in
/-- A constructive description of the red set in any real inner-product space. -/
theorem avoids {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Avoids (fun x : E => Red 65 14 (14 * ‖x‖^2)) (3/4) 21 := by
  sorry

end EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement

namespace EuclideanRamsey.ErdosQuadraticCover.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open scoped InnerProductSpace in
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
omit [InnerProductSpace ℝ E] in
/-- For integer period `p > 0` and width `s ≤ p`, the floor colouring `colour p s R` is red
at `x` exactly when `R‖x‖²` lies in the half-open stripe `Red p s`. -/
theorem colour_true_iff {p s : ℕ} (hp : 0 < p) (hs : s ≤ p) (R : ℝ) (x : E) :
    colour p s R x = true ↔ Red p s (R * ‖x‖^2) := by
  sorry

/-- A checked cover implies a red point in every quadratic sequence of
length M with leading coefficient u, for arbitrary real β and γ. -/
theorem quadratic_hits {p s u : ℚ} {M : ℕ} (hp : 0 < p) (cs : List Cell)
    (hc : Bounds p 0 cs) (hcell : ∀ c ∈ cs, CellOK p s u M c)
    (β γ : ℝ) : ∃ k : ℕ, k < M ∧ Red p s ((u : ℝ) * k^2 + β * k + γ) := by
  sorry

end EuclideanRamsey.ErdosQuadraticCover.Statement
