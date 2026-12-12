import EuclideanRamsey.ErdosQuadraticCoverThreeQuartersData
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The squared spacing ratio 3/4 in arXiv:2611.12360v1

The paper asks in the last paragraph of "The 21-term bound" whether
`E^n ↛ (ℓ₃, α ℓ₂₁)` for every positive integer n at four remaining
ratios. This file proves the case α² = 3/4. The parameters p=65, s=14,
R=14 and U=21/2 were found by an exact search over spherical stripe
colourings on 2026-12-11. The rational cells are in
`EuclideanRamsey/ErdosQuadraticCoverThreeQuartersData.lean`, and the kernel checks them here.

The remaining three ratios are independent open cases. The theorem
`nonArrow` gives a red/blue colouring for all dimensions and every
translate and orientation of the two arithmetic progressions.
-/

namespace EuclideanRamsey.ErdosQuadraticCoverThreeQuarters

open ErdosQuadraticCover

theorem bounds_ok : Bounds 65 0 cells := by decide +kernel

theorem cells_ok : ∀ c ∈ cells, CellOK 65 14 (21/2) 21 c := by decide +kernel

/-- A constructive description of the red set in any real inner-product space. -/
theorem avoids {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Avoids (fun x : E => Red 65 14 (14 * ‖x‖^2)) (3/4) 21 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    (spherical_avoids (E := E) (p := 65) (s := 14) (R := 14) (u := 21/2) (q := 3/4)
      (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cells bounds_ok cells_ok)

/-- Explicit two-colouring of every finite-dimensional real Euclidean space.
`true` denotes red. Both progressions have positive length and spacing. -/
theorem nonArrow (n : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin n) → Bool,
      (∀ x v, ‖v‖ = 1 → ∃ k : ℕ, k < 3 ∧ c (x + (k : ℝ) • v) = false) ∧
      (∀ x v, ‖v‖ = Real.sqrt (3/4 : ℝ) →
        ∃ k : ℕ, k < 21 ∧ c (x + (k : ℝ) • v) = true) := by
  refine ⟨colour 65 14 14, ?_, ?_⟩
  · intro x v hv
    obtain ⟨k, hk, hred⟩ :=
      (avoids (E := EuclideanSpace ℝ (Fin n))).1 x v (by rw [hv]; norm_num)
    refine ⟨k, hk, Bool.eq_false_iff.mpr ?_⟩
    intro h
    exact hred ((colour_true_iff (by decide : 0 < (65 : ℕ))
      (by decide : (14 : ℕ) ≤ 65) _ _).mp h)
  · intro x v hv
    have hsq : ‖v‖^2 = (3/4 : ℝ) := by rw [hv, Real.sq_sqrt (by norm_num)]
    obtain ⟨k, hk, hred⟩ := (avoids (E := EuclideanSpace ℝ (Fin n))).2 x v hsq
    exact ⟨k, hk, (colour_true_iff (by decide : 0 < (65 : ℕ))
      (by decide : (14 : ℕ) ≤ 65) _ _).mpr hred⟩

#print axioms nonArrow

end EuclideanRamsey.ErdosQuadraticCoverThreeQuarters
