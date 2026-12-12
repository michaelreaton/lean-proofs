import Feigenbaum.FeigenbaumCheck
import Feigenbaum.FeigenbaumDeriv

/-!
# The fixed point is normalised

A fixed point `f` of `T` near the data satisfies `G f 0 = 1` exactly, so the Feigenbaum
function is `G f` itself, with no rescaling.  `fixed_point_function` collects its properties.
-/

namespace Feigenbaum

open Set

/-- The scalar argument: `c = 1` is the only solution of the normalisation equation near `1`. -/
theorem c_eq_one_aux {l c D δ' n : ℝ} (hc1 : 98 / 100 ≤ c) (hc2 : c ≤ 102 / 100)
    (hl : l ≤ 2 / 5) (hD : D ≤ -2)
    (heq : -l * (c - 1) = (2 / 5) * (c ^ 2 - 1) * D + δ') (hn : n ≤ 1 / 10 ^ 6)
    (hδ : |δ'| ≤ n * (5 / 3 * |(2 / 5) * (c ^ 2 - 1)|)) : c = 1 := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = c - 1 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = -l - (2 / 5) * (c + 1) * D := ⟨_, rfl⟩
  have hsK : s * K = δ' := by
    rw [hKdef, hsdef]; linear_combination heq
  have hK : 1 ≤ K := by
    rw [hKdef]
    have h1 : 198 / 100 * 2 ≤ (c + 1) * (-D) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have habs : |s| * K = |δ'| := by
    rw [← hsK, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < K)]
  have hs0 : (0 : ℝ) ≤ |s| := abs_nonneg s
  have hW : |(2 / 5 : ℝ) * (c ^ 2 - 1)| ≤ |s| := by
    have e1 : (2 / 5 : ℝ) * (c ^ 2 - 1) = ((2 / 5) * (c + 1)) * s := by rw [hsdef]; ring
    rw [e1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 / 5 * (c + 1))]
    have h2 : (2 / 5 : ℝ) * (c + 1) ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right h2 hs0).trans (by rw [one_mul])
  have hδs : |δ'| ≤ 1 / 10 ^ 5 * |s| := by
    have hW0 : (0 : ℝ) ≤ 5 / 3 * |(2 / 5 : ℝ) * (c ^ 2 - 1)| := by positivity
    have h1 : n * (5 / 3 * |(2 / 5 : ℝ) * (c ^ 2 - 1)|)
        ≤ 1 / 10 ^ 6 * (5 / 3 * |(2 / 5 : ℝ) * (c ^ 2 - 1)|) :=
      mul_le_mul_of_nonneg_right hn hW0
    linarith
  have h1 : |s| * 1 ≤ |s| * K := mul_le_mul_of_nonneg_left hK hs0
  have hs00 : |s| ≤ 0 := by linarith
  have hs000 : s = 0 := abs_eq_zero.mp (le_antisymm hs00 hs0)
  rw [hsdef] at hs000
  linarith

/-- The value at `0` of a point of the ball is close to `1`. -/
theorem G_zero_near {fbL : List ℚ} {r : ℝ} {f : X} (hH : Hyp (ev fbL) r)
    (hf : ‖f - ev fbL‖ ≤ r) (hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100) :
    98 / 100 ≤ G f 0 ∧ G f 0 ≤ 102 / 100 := by
  have ht25 : |(-2 / 5 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have ec : G f 0 = evl (-2 / 5) f := by unfold G; norm_num
  have h1 : |evl (-2 / 5) f - evl (-2 / 5) (ev fbL)| ≤ r := by
    rw [← evl_sub_eq ht25]; exact (abs_evl_le ht25 _).trans hf
  have h2 := abs_le.mp h1
  have h3 := abs_le.mp hc
  have hr2 : r ≤ 1 / 100 := hH.r1.trans (by norm_num)
  rw [ec]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Increment of the function between two arguments, in divided-difference form. -/
theorem evl_increment {fbL : List ℚ} {f : X} {t : ℝ} (ht : |t| ≤ 2 / 5) :
    ∃ D δ' : ℝ, evl t f - evl 0 f = t * D + δ'
      ∧ |D - ((fbL.getD 1 0 : ℚ) : ℝ)|
        ≤ ((2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) : ℚ) : ℝ)
      ∧ |δ'| ≤ ‖f - ev fbL‖ * (5 / 3 * |t|) := by
  have h0_abs : |(0 : ℝ)| ≤ 2 / 5 := by rw [abs_zero]; norm_num
  have htQ : |t| ≤ ((2 / 5 : ℚ) : ℝ) := by push_cast; exact ht
  have h0Q : |(0 : ℝ)| ≤ ((2 / 5 : ℚ) : ℝ) := by push_cast; exact h0_abs
  have split : ∀ τ : ℝ, |τ| ≤ 1 → evl τ f = pev fbL τ + evl τ (f - ev fbL) := by
    intro τ hτ
    rw [← evl_ev hτ, ← evl_add hτ]
    congr 1; abel
  have e1 := split t (ht.trans (by norm_num))
  have e2 := split 0 (h0_abs.trans (by norm_num))
  have hsub := pev_sub t 0 fbL
  have hδ := abs_evl_sub_evl_le ht h0_abs (f - ev fbL)
  rw [sub_zero] at hδ hsub
  refine ⟨pD t 0 fbL, evl t (f - ev fbL) - evl 0 (f - ev fbL), ?_, abs_pD_sub_le htQ h0Q fbL, hδ⟩
  rw [e1, e2, ← hsub]; ring

/-- A fixed point of `T` in the ball has `G f 0 = 1`. -/
theorem G_zero_eq_one {fbL : List ℚ} {r : ℝ} {f : X} (hH : Hyp (ev fbL) r)
    (hf : ‖f - ev fbL‖ ≤ r) (hT : T f = f) (hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100)
    (E : ℚ) (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) : G f 0 = 1 := by
  have hs : ‖sig (lam f)‖ ≤ 1 := (hH.norm_sig hf).trans (by norm_num)
  have hq : ‖qOf f‖ ≤ 1 := (hH.norm_qOf hf).trans (by norm_num)
  have hllo := hH.lam_lo hf
  have hl : lam f ≠ 0 := by linarith
  obtain ⟨hc1, hc2⟩ := G_zero_near hH hf hc
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = G f 0 := ⟨_, rfl⟩
  rw [← hcdef] at hc1 hc2 ⊢
  have hFE := functional_equation hT hs hq hl (x := 0) (by norm_num)
  rw [mul_zero, ← hcdef] at hFE
  have eGc : G f c = evl ((2 / 5) * (c ^ 2 - 1)) f := rfl
  have eG1 : G f 1 = evl 0 f := by unfold G; norm_num
  have hc2a : c ^ 2 ≤ 21 / 20 := by nlinarith
  have hc2b : 19 / 20 ≤ c ^ 2 := by nlinarith
  have htc_abs : |(2 / 5 : ℝ) * (c ^ 2 - 1)| ≤ 2 / 5 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨D, δ', h1, hD, hδ⟩ := evl_increment (fbL := fbL) (f := f) htc_abs
  have hE' : ((2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) : ℚ) : ℝ)
      ≤ (E : ℝ) := castLe hE
  have hup' : ((fbL.getD 1 0 : ℚ) : ℝ) + E + 1 / 10 ^ 5 ≤ -2 := by
    have h := castLe hup; push_cast at h; exact h
  have hDle : D ≤ -2 := by
    have h := (abs_le.mp (hD.trans hE')).2
    linarith
  have heq : -(lam f) * (c - 1) = (2 / 5) * (c ^ 2 - 1) * D + δ' := by
    rw [← eGc, ← eG1, hFE] at h1
    rw [← h1, lam_eq_G f]; ring
  exact c_eq_one_aux hc1 hc2 (hH.lam_hi hf) hDle heq (hf.trans hH.r1) hδ

/-- The properties of the function `G f` of a fixed point `f` of `T` in the ball. -/
theorem fixed_point_function {fbL : List ℚ} {r : ℚ} {f : X} (hH : Hyp (ev fbL) (r : ℝ))
    (hf : ‖f - ev fbL‖ ≤ (r : ℝ)) (hT : T f = f)
    (hc0 : |pevQ fbL (-2 / 5) - 1| ≤ 1 / 100) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2)
    (hlo : -(fbL.getD 1 0) + E + 1 / 10 ^ 5 ≤ 14 / 3) :
    AnalyticOnNhd ℝ (G f) (Icc (-1) 1) ∧ (∀ x, G f (-x) = G f x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, G f x ∈ Icc (-1 : ℝ) 1) ∧ G f 0 = 1 ∧ G f 1 = -(lam f) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, G f (G f (lam f * x)) = -(lam f) * G f x := by
  have ht : |(-2 / 5 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100 := by
    have h := castLe hc0
    push_cast at h
    rw [evl_ev ht]
    have e1 := pev_cast fbL (-2 / 5)
    push_cast at e1
    rw [e1]
    exact h
  have hs : ‖sig (lam f)‖ ≤ 1 := (hH.norm_sig hf).trans (by norm_num)
  have hq : ‖qOf f‖ ≤ 1 := (hH.norm_qOf hf).trans (by norm_num)
  have hl : lam f ≠ 0 := by linarith [hH.lam_lo hf]
  have h01 := G_zero_eq_one hH hf hT hc E hE hup
  have e0 : G f 0 = evl (-2 / 5) f := by unfold G; norm_num
  have hup2 : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ 0 := hup.trans (by norm_num)
  have hx2 : ∀ x ∈ Icc (-1 : ℝ) 1, x ^ 2 ≤ 1 := fun x hx => by nlinarith [hx.1, hx.2]
  refine ⟨?_, ?_, ?_, h01, ?_, ?_⟩
  · intro x hx
    have h2 := hx2 x hx
    have hτ : |(2 / 5 : ℝ) * (x ^ 2 - 1)| < 1 :=
      abs_lt.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩
    have ha := analyticAt_evl f hτ
    have hin : AnalyticAt ℝ (fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1)) x := by fun_prop
    exact AnalyticAt.comp (g := fun s => evl s f)
      (f := fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1)) ha hin
  · intro x
    unfold G
    rw [neg_sq]
  · intro x hx
    have h2 := hx2 x hx
    have hr := range_bounds hf hH.r1 E hE hup2 hlo (by rw [← e0, h01]; norm_num)
      (t := (2 / 5) * (x ^ 2 - 1)) (by nlinarith [sq_nonneg x]) (by linarith)
    rw [← e0, h01] at hr
    exact hr
  · rw [lam_eq_G, neg_neg]
  · intro x hx
    exact functional_equation hT hs hq hl (by linarith [hx2 x hx])

end Feigenbaum
