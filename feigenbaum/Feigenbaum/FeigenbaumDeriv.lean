import Feigenbaum.FeigenbaumFixedPoint

/-!
# The derivative of the renormalisation operator

* `T_spec`, `lam_eq_G`: in function terms `T` is the period-doubling operator
  `g ↦ -(1/λ) g ∘ g (λ ·)`, `λ = -g 1`.
* `hasFDerivAt_T`: `T` is Fréchet differentiable with derivative `Lfun f` (as the bounded
  operator `LL f`).
* `Lfun_perturb`: the derivative at a nearby point differs from the derivative at the base
  point by a small operator.
-/

namespace Feigenbaum

open Metric Set Filter Topology

variable {fb f : X} {R r r' : ℝ}

/-! ### `T` is the doubling operator -/

theorem evl_zero (f : X) : evl 0 f = f 0 := by
  unfold evl
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

theorem lam_eq_G (f : X) : lam f = -G f 1 := by
  have e1 : G f 1 = evl 0 f := by unfold G; norm_num
  rw [e1, evl_zero]
  rfl

/-- In function terms, `T f` is `x ↦ -(1/λ) g (g (λ x))` with `g = G f`, `λ = lam f`. -/
theorem T_spec (hs : ‖sig (lam f)‖ ≤ 1) (hq : ‖qOf f‖ ≤ 1) {x : ℝ} (hx : x ^ 2 ≤ 7 / 2) :
    G (T f) x = -(lam f)⁻¹ * G f (G f (lam f * x)) := by
  have ht := abs_arg_le hx
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (2 / 5) * (x ^ 2 - 1) := ⟨_, rfl⟩
  rw [← htdef] at ht
  have e1 : evl t (sig (lam f)) = (2 / 5) * ((lam f * x) ^ 2 - 1) := by
    unfold sig c1
    rw [evl_sub_eq ht, evl_smul, evl_smul, evl_add ht, evl_smul, evl_one, evl_w, htdef]
    ring
  have e2 : evl t (pOf f) = G f (lam f * x) := by
    unfold pOf G
    rw [evl_subst ht hs, e1]
  have e3 : evl t (qOf f) = (2 / 5) * (G f (lam f * x) ^ 2 - 1) := by
    unfold qOf
    rw [evl_smul, evl_sub_eq ht, evl_pow ht, evl_one, e2]
  have e4 : evl t (cOf f) = G f (G f (lam f * x)) := by
    unfold cOf
    rw [evl_subst ht hq, e3]
    rfl
  have e5 : G (T f) x = evl t (T f) := by rw [htdef]; rfl
  rw [e5]
  unfold T
  rw [evl_smul, e4]

/-! ### Differentiability -/

/-- Moving the base point of the standing hypotheses. -/
theorem Hyp.shift (h : Hyp fb R) (hf : ‖f - fb‖ ≤ r) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hrr : r + r' ≤ R) (hq : ‖qOf fb‖ + 244 / 5 * r ≤ 694 / 1000) : Hyp f r' := by
  have hfR : ‖f - fb‖ ≤ R := hf.trans (by linarith)
  have hn := norm_le_insert' f fb
  have hl := abs_le.mp (abs_lam_sub_le f fb)
  have hqs := (q_stage h hfR h.self_mem).1
  have hq2 := norm_le_insert' (qOf f) (qOf fb)
  have h1 := h.r1
  have h2 := h.F
  have h3 := h.l1
  have h4 := h.l2
  refine ⟨hr', ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · have h5 : 244 / 5 * ‖f - fb‖ ≤ 244 / 5 * r := by linarith
    linarith

/-- `T` is Fréchet differentiable at `f`, with derivative `Lfun f`. -/
theorem hasFDerivAt_T (h : Hyp f r') (hr' : 0 < r') (hs : ‖sig (lam f)‖ ≤ 1)
    (hq : ‖qOf f‖ ≤ 1) : HasFDerivAt T (LL f hs hq) f := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hpos : 0 < min r' (c / 10 ^ 6) := lt_min hr' (by positivity)
  filter_upwards [Metric.ball_mem_nhds f hpos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx1 : ‖x - f‖ ≤ r' := (hx.trans_le (min_le_left _ _)).le
  have hx2 : ‖x - f‖ ≤ c / 10 ^ 6 := (hx.trans_le (min_le_right _ _)).le
  have h1 := h.r1
  have h2 := h.F
  have h3 := h.l1
  have h4 := h.l2
  have h' : Hyp f ‖x - f‖ :=
    ⟨norm_nonneg _, hx1.trans h1, by linarith, by linarith, by linarith, h.q⟩
  have key := T_nearLin h' le_rfl h'.self_mem
  rw [LL_apply]
  refine key.trans ?_
  have h5 : 10 ^ 6 * ‖x - f‖ ≤ c := by
    rw [le_div_iff₀ (by positivity)] at hx2
    linarith
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- The derivative at a point of the ball is close to the derivative at the base point. -/
theorem Lfun_perturb (h : Hyp fb R) (hf : ‖f - fb‖ ≤ r) (hr : 0 ≤ r) (hrR : r < R)
    (hqq : ‖qOf fb‖ + 244 / 5 * r ≤ 694 / 1000) (d : X) :
    ‖Lfun f d - Lfun fb d‖ ≤ 2 * 10 ^ 6 * R * ‖d‖ := by
  have hR0 : 0 ≤ R := h.r0
  have hfR : ‖f - fb‖ ≤ R := hf.trans hrR.le
  have hf' : Hyp f (R - r) := h.shift hf hr (by linarith) (by linarith) hqq
  have hsb : ‖sig (lam fb)‖ ≤ 1 := (h.norm_sig h.self_mem).trans (by norm_num)
  have hqb : ‖qOf fb‖ ≤ 1 := (h.norm_qOf h.self_mem).trans (by norm_num)
  have hsf : ‖sig (lam f)‖ ≤ 1 := (h.norm_sig hfR).trans (by norm_num)
  have hqf : ‖qOf f‖ ≤ 1 := (h.norm_qOf hfR).trans (by norm_num)
  rw [← LL_apply f hsf hqf, ← LL_apply fb hsb hqb]
  by_cases hd : d = 0
  · rw [hd]; simp
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hρ : 0 < R - r := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (R - r) / ‖d‖ := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hsdef]; positivity
  have hnd : ‖s • d‖ = R - r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hsdef]
    field_simp
  have e1 : (f + s • d) - f = s • d := by abel
  have m1 : ‖(f + s • d) - f‖ ≤ R - r := by rw [e1, hnd]
  have m2 : ‖(f + s • d) - fb‖ ≤ R := by
    have e2 : (f + s • d) - fb = s • d + (f - fb) := by abel
    rw [e2]
    have := norm_add_le (s • d) (f - fb)
    linarith
  have k1 := T_nearLin h m2 hfR
  have k2 := T_nearLin hf' m1 hf'.self_mem
  rw [e1] at k1 k2
  rw [← LL_apply fb hsb hqb] at k1
  rw [← LL_apply f hsf hqf] at k2
  have k3 : ‖LL f hsf hqf (s • d) - LL fb hsb hqb (s • d)‖ ≤ 2 * 10 ^ 6 * R * ‖s • d‖ := by
    have e3 : LL f hsf hqf (s • d) - LL fb hsb hqb (s • d)
        = (T (f + s • d) - T f - LL fb hsb hqb (s • d))
          - (T (f + s • d) - T f - LL f hsf hqf (s • d)) := by abel
    rw [e3]
    have t1 := _root_.norm_sub_le (T (f + s • d) - T f - LL fb hsb hqb (s • d))
      (T (f + s • d) - T f - LL f hsf hqf (s • d))
    have t2 : 10 ^ 6 * (R - r) * ‖s • d‖ ≤ 10 ^ 6 * R * ‖s • d‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  rw [map_smul, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hspos] at k3
  have k4 : s * ‖LL f hsf hqf d - LL fb hsb hqb d‖ ≤ s * (2 * 10 ^ 6 * R * ‖d‖) := by
    linarith
  exact le_of_mul_le_mul_left k4 hspos

end Feigenbaum
