import FigureEight.FigureEightCheck
import FigureEight.FigureEightNewton

/-!
# From a passing certificate to a zero of the figure-eight equations

`finalOK` is the last rational check (radius and contraction). `cert_zero` combines
`cert_bounds`, the expansion `Fm_expand`, the Lipschitz bound `Nm_lip` and the contraction
theorem `exists_zero_of_bounds`, and removes the preconditioner `m̄` using its invertibility.
-/

namespace FigureEight

open Metric

/-- The radius and contraction inequalities, in exact rational arithmetic. -/
def finalOK (C : Cert) (nr dr : ℕ) : Bool :=
  let D : ℚ := C.DEN
  let Z0 : ℚ := max (((C.nbb : ℚ) + C.nbr) / D) (((C.nrb : ℚ) + C.nrr) / D)
  let α : ℚ := ((C.nAb : ℚ) + C.nAr) / D
  let Y : ℚ := max ((C.nYb : ℚ) / C.DY) ((C.nYr : ℚ) / C.DY)
  let M : ℚ := (C.nM : ℚ) / D
  let mn : ℚ := (C.nm : ℚ) / D
  let r : ℚ := (nr : ℚ) / dr
  let s : ℚ := α * r
  let K : ℚ := max 1 mn * (12 * s * (M + s) ^ 2)
  decide (Y + (Z0 + K * α) * r ≤ r) && decide (Z0 + K * α < 1) && decide (C.nrr < C.DEN)

/-- All the Boolean checks of a certificate. -/
structure Passes (C : Cert) (nr dr : ℕ) : Prop where
  hS : 0 < C.S
  hDEN : 0 < C.DEN
  hDY : 0 < C.DY
  htd : 0 < C.td
  hdr : 0 < dr
  h1 : derivedOK C = true
  h2 : colsOK (colBok C) (-(C.N : ℤ)) C.colsB = true
  h3 : colsOK (colRok C) (-(C.N : ℤ)) C.colsR = true
  h4 : C.colsB.length = 2 * C.N + 1
  h5 : C.colsR.length = 2 * C.N + 1
  h6 : tailOK C = true
  h7 : boundsOK C = true
  h8 : finalOK C nr dr = true

/-- A passing certificate yields a unique zero of `Fm m̄` near `ū` in the coordinates `ū + A v`. -/
theorem cert_newton (C : Cert) (nr dr : ℕ) (hP : Passes C nr dr) :
    ∃ v : L × L, ‖v‖ ≤ (nr : ℝ) / dr ∧ Fm C.mb ((C.bb, C.rb) + C.A v) = 0 ∧
      ∀ w : L × L, ‖w‖ ≤ (nr : ℝ) / dr → Fm C.mb ((C.bb, C.rb) + C.A w) = 0 → w = v := by
  have hB := cert_bounds C hP.hS hP.hDEN hP.hDY hP.htd hP.h1 hP.h2 hP.h3 hP.h4 hP.h5 hP.h6 hP.h7
  have h8 := hP.h8
  simp only [finalOK, Bool.and_eq_true, decide_eq_true_eq] at h8
  obtain ⟨⟨hrad, hκ⟩, _⟩ := h8
  have hDr : (0 : ℝ) < C.DEN := by exact_mod_cast hP.hDEN
  have hDYr : (0 : ℝ) < C.DY := by exact_mod_cast hP.hDY
  have hdrr : (0 : ℝ) < dr := by exact_mod_cast hP.hdr
  set D : ℝ := (C.DEN : ℝ)
  set Z0 : ℝ := max (((C.nbb : ℝ) + C.nbr) / D) (((C.nrb : ℝ) + C.nrr) / D) with hZ0
  set α : ℝ := ((C.nAb : ℝ) + C.nAr) / D with hα
  set Y : ℝ := max ((C.nYb : ℝ) / C.DY) ((C.nYr : ℝ) / C.DY) with hY
  set M : ℝ := (C.nM : ℝ) / D with hM
  set mn : ℝ := (C.nm : ℝ) / D with hmn
  set r : ℝ := (nr : ℝ) / dr with hr
  set s : ℝ := α * r with hs
  set K : ℝ := max 1 mn * (12 * s * (M + s) ^ 2) with hK
  have hrad' : Y + (Z0 + K * α) * r ≤ r := by
    have := (Rat.cast_le (K := ℝ)).mpr hrad
    push_cast at this
    exact this
  have hκ' : Z0 + K * α < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hκ
    push_cast at this
    exact this
  have hr0 : 0 ≤ r := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hZ00 : 0 ≤ Z0 := le_max_of_le_left (by positivity)
  refine exists_zero_of_bounds (Fm C.mb) (C.bb, C.rb) C.J C.A (Nm C.bb C.rb C.mb)
    (fun h => Fm_expand C.bb C.rb C.mb h) (Nm_zero _ _ _) hr0 hα0 hK0 hZ00 hB.hY hB.hZ hB.hA
    ?_ hrad' hκ'
  intro h h' hh hh'
  refine (Nm_lip C.bb C.rb C.mb hM0 hs0 hB.hE hB.hr h h' hh hh').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_right (max_le_max le_rfl hB.hm) (by positivity)

/-- The preconditioner of a passing certificate is invertible. -/
theorem cert_mb_unit (C : Cert) (nr dr : ℕ) (hP : Passes C nr dr) : IsUnit C.mb := by
  have hB := cert_bounds C hP.hS hP.hDEN hP.hDY hP.htd hP.h1 hP.h2 hP.h3 hP.h4 hP.h5 hP.h6 hP.h7
  have h8 := hP.h8
  simp only [finalOK, Bool.and_eq_true, decide_eq_true_eq] at h8
  have hlt : ‖(1 : L) - C.tau • (C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb))))‖ < 1 := by
    refine hB.hU.trans_lt ?_
    have hDr : (0 : ℝ) < C.DEN := by exact_mod_cast hP.hDEN
    rw [div_lt_one hDr]
    exact_mod_cast h8.2
  have hu := (Units.oneSub _ hlt).isUnit
  rw [Units.val_oneSub, sub_sub_cancel, ← mul_smul_comm] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- A passing certificate yields a zero `(b, ρ)` of the figure-eight equations within distance
`α r` of the certified approximation. -/
theorem cert_zero (C : Cert) (nr dr : ℕ) (hP : Passes C nr dr) :
    ∃ b ρ : L, ‖b - C.bb‖ ≤ ((C.nAb : ℝ) + C.nAr) / C.DEN * ((nr : ℝ) / dr) ∧
      ‖ρ - C.rb‖ ≤ ((C.nAb : ℝ) + C.nAr) / C.DEN * ((nr : ℝ) / dr) ∧
      b = omL (omL b * ρ ^ 3) ∧ ρ ^ 2 * (omL b * R (omL b)) = 1 := by
  have hB := cert_bounds C hP.hS hP.hDEN hP.hDY hP.htd hP.h1 hP.h2 hP.h3 hP.h4 hP.h5 hP.h6 hP.h7
  obtain ⟨v, hv, hF, -⟩ := cert_newton C nr dr hP
  set u := (C.bb, C.rb) + C.A v with hu
  have hAv : ‖C.A v‖ ≤ ((C.nAb : ℝ) + C.nAr) / C.DEN * ((nr : ℝ) / dr) :=
    (hB.hA v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine ⟨u.1, u.2, ?_, ?_, ?_, ?_⟩
  · have : u.1 - C.bb = (C.A v).1 := by simp [hu]
    rw [this]; exact (norm_fst_le _).trans hAv
  · have : u.2 - C.rb = (C.A v).2 := by simp [hu]
    rw [this]; exact (norm_snd_le _).trans hAv
  · have := congrArg Prod.fst hF
    simp only [Fm, Prod.fst_zero] at this
    exact sub_eq_zero.mp this
  · have := congrArg Prod.snd hF
    simp only [Fm, Prod.snd_zero] at this
    exact sub_eq_zero.mp ((cert_mb_unit C nr dr hP).mul_right_eq_zero.mp this)

end FigureEight
