import Feigenbaum.FeigenbaumOperator

/-!
# From a contraction to the Feigenbaum function

* `exists_fixed_point`: the quasi-Newton map `u ↦ u - (T - 1) (fb + A u)` is a contraction of a
  small ball as soon as a column bound `κ0`, a residual `Y` and the bound `a0` on the
  approximate inverse `A` satisfy two numerical inequalities; so `T` has a fixed point within
  `r` of `fb`.
* `LL`: the linear part `Lfun fb` as a bounded operator.
* `feigenbaum_of_fixed`: a fixed point of `T` in coefficient form gives a real function `g`
  with `g 0 = 1`, `g 1 = -λ` and `g (g (λ x)) = -λ g x` on `[-1,1]`, analytic near `[-1,1]`.
-/

namespace Feigenbaum

open Metric Set

variable {fb : X} {r : ℝ}

/-- Fixed point of `T` near `fb` from numerical bounds (a Newton–Kantorovich argument). -/
theorem exists_fixed_point {ρu a0 κ0 Y : ℝ} (h : Hyp fb r) (A : X →L[ℝ] X)
    (hA : ∀ u, ‖A u‖ ≤ a0 * ‖u‖) (ha0 : 0 ≤ a0) (hρ : 0 ≤ ρu) (hr : a0 * ρu ≤ r)
    (hκ : ∀ u, ‖u - (Lfun fb (A u) - A u)‖ ≤ κ0 * ‖u‖) (hκ0 : 0 ≤ κ0)
    (hY : ‖T fb - fb‖ ≤ Y)
    (hκ1 : κ0 + 10 ^ 6 * r * a0 < 1)
    (hball : Y + (κ0 + 10 ^ 6 * r * a0) * ρu ≤ ρu) :
    ∃ f : X, ‖f - fb‖ ≤ r ∧ T f = f := by
  have hr0 := h.r0
  have hK0 : 0 ≤ κ0 + 10 ^ 6 * r * a0 := by positivity
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : X → X, ∀ u, Ψ u = u - (T (fb + A u) - (fb + A u)) := ⟨_, fun _ => rfl⟩
  have hin : ∀ u : X, ‖u‖ ≤ ρu → ‖(fb + A u) - fb‖ ≤ r := by
    intro u hu
    rw [add_sub_cancel_left]
    exact (hA u).trans ((mul_le_mul_of_nonneg_left hu ha0).trans hr)
  have hlip : ∀ u1 u2 : X, ‖u1‖ ≤ ρu → ‖u2‖ ≤ ρu →
      ‖Ψ u1 - Ψ u2‖ ≤ (κ0 + 10 ^ 6 * r * a0) * ‖u1 - u2‖ := by
    intro u1 u2 h1 h2
    have hf : (fb + A u1) - (fb + A u2) = A (u1 - u2) := by rw [map_sub]; abel
    have e : Ψ u1 - Ψ u2 = ((u1 - u2) - (Lfun fb (A (u1 - u2)) - A (u1 - u2)))
        - (T (fb + A u1) - T (fb + A u2) - Lfun fb (A (u1 - u2))) := by
      rw [hΨ, hΨ, map_sub]; abel
    rw [e]
    have t1 := hκ (u1 - u2)
    have t2 := T_nearLin h (hin u1 h1) (hin u2 h2)
    rw [hf] at t2
    have t3 := hA (u1 - u2)
    have t4 : 10 ^ 6 * r * ‖A (u1 - u2)‖ ≤ 10 ^ 6 * r * (a0 * ‖u1 - u2‖) :=
      mul_le_mul_of_nonneg_left t3 (by positivity)
    have t5 := _root_.norm_sub_le ((u1 - u2) - (Lfun fb (A (u1 - u2)) - A (u1 - u2)))
      (T (fb + A u1) - T (fb + A u2) - Lfun fb (A (u1 - u2)))
    linarith
  have hΨ0 : Ψ 0 = -(T fb - fb) := by rw [hΨ]; simp
  have hmaps : MapsTo Ψ (closedBall (0 : X) ρu) (closedBall (0 : X) ρu) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    have h1 := hlip u 0 hu (by simpa using hρ)
    rw [sub_zero] at h1
    have h2 := norm_le_insert' (Ψ u) (Ψ 0)
    rw [hΨ0, norm_neg] at h2
    have h3 : (κ0 + 10 ^ 6 * r * a0) * ‖u‖ ≤ (κ0 + 10 ^ 6 * r * a0) * ρu :=
      mul_le_mul_of_nonneg_left hu hK0
    rw [hΨ0] at h1
    linarith
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = κ0 + 10 ^ 6 * r * a0 := ⟨⟨_, hK0⟩, rfl⟩
  have hcontr : ContractingWith K (hmaps.restrict Ψ _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · have : (K : ℝ) < ((1 : NNReal) : ℝ) := by rw [hK]; simpa using hκ1
      exact_mod_cast this
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hK]
      exact hlip x y (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2)
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (x := 0) (mem_closedBall_self hρ) (edist_ne_top _ _)
  refine ⟨fb + A y, hin y (mem_closedBall_zero_iff.mp hy), ?_⟩
  have h1 : Ψ y = y := hfix
  rw [hΨ] at h1
  exact sub_eq_zero.mp (sub_eq_self.mp h1)

/-! ### The linear part as a bounded operator -/

/-- `d ↦ lam d` as a bounded functional. -/
noncomputable def lamL : X →L[ℝ] ℝ := -c0

theorem lamL_apply (d : X) : lamL d = lam d := rfl

/-- `Lfun fb` as a bounded operator. -/
noncomputable def LL (fb : X) (hs : ‖sig (lam fb)‖ ≤ 1) (hq : ‖qOf fb‖ ≤ 1) : X →L[ℝ] X :=
  ((lam fb)⁻¹ ^ 2) • (lamL.smulRight (cOf fb))
    - (lam fb)⁻¹ • (subL (qOf fb) hq
      + (ContinuousLinearMap.mul ℝ X (dsub fb (qOf fb))).comp
        ((4 / 5 : ℝ) • ((ContinuousLinearMap.mul ℝ X (pOf fb)).comp
          (subL (sig (lam fb)) hs
            + (ContinuousLinearMap.mul ℝ X (dsub fb (sig (lam fb)))).comp
              ((2 * lam fb) • (lamL.smulRight c1))))))

theorem LL_apply (fb : X) (hs : ‖sig (lam fb)‖ ≤ 1) (hq : ‖qOf fb‖ ≤ 1) (d : X) :
    LL fb hs hq d = Lfun fb d := by
  simp only [LL, Lfun, Cfun, Qfun, Pfun, Vfun, _root_.sub_apply,
    _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.mul_apply', subL_apply, lamL_apply, smul_smul]
  rw [mul_comm ((lam fb)⁻¹ ^ 2) (lam d)]

/-! ### From coefficients to a function -/

theorem evl_sub_eq {t : ℝ} (ht : |t| ≤ 1) (a b : X) : evl t (a - b) = evl t a - evl t b := by
  have h := (evlL t ht).map_sub a b
  simpa [evlL_apply] using h

theorem evl_subst {t : ℝ} (ht : |t| ≤ 1) {v : X} (hv : ‖v‖ ≤ 1) (a : X) :
    evl t (sub a v) = evl (evl t v) a := by
  have h := (sub_hasSum hv a).mapL (evlL t ht)
  have h' : HasSum (fun k => a k * evl t v ^ k) (evl t (sub a v)) := by
    refine h.congr_fun fun k => ?_
    rw [evlL_apply, evl_smul, evl_pow ht]
  exact h'.tsum_eq.symm

/-- The even function `x ↦ f (x²)` of the coefficient sequence `f` (centre `1`, radius `5/2`). -/
noncomputable def G (f : X) (x : ℝ) : ℝ := evl ((2 / 5) * (x ^ 2 - 1)) f

theorem abs_arg_le {x : ℝ} (hx : x ^ 2 ≤ 7 / 2) : |(2 / 5 : ℝ) * (x ^ 2 - 1)| ≤ 1 := by
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Cvitanović–Feigenbaum equation for the function of a fixed point of `T`. -/
theorem functional_equation {f : X} (hT : T f = f) (hs : ‖sig (lam f)‖ ≤ 1)
    (hq : ‖qOf f‖ ≤ 1) (hl : lam f ≠ 0) {x : ℝ} (hx : x ^ 2 ≤ 7 / 2) :
    G f (G f (lam f * x)) = -(lam f) * G f x := by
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
  have e5 : G f x = -(lam f)⁻¹ * G f (G f (lam f * x)) := by
    have : G f x = evl t (T f) := by rw [hT, htdef]; rfl
    rw [this]
    unfold T
    rw [evl_smul, e4]
  rw [e5]
  field_simp

theorem analyticAt_evl (f : X) {τ : ℝ} (hτ : |τ| < 1) : AnalyticAt ℝ (fun s => evl s f) τ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (fun n => f n)
  have hrad : ((1 : NNReal) : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    have : (fun n => ‖p n‖ * ((1 : NNReal) : ℝ) ^ n) = fun n => |f n| := by
      funext n
      simp [p]
    rw [this]
    exact summable_abs f
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simp) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have hsum : (fun s => evl s f) = p.sum := by
    funext s
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) (fun n => f n) s
    simp only [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] at this
    rw [this]
    rfl
  rw [hsum]
  refine hball.analyticAt_of_mem ?_
  have hd : edist τ (0 : ℝ) < 1 := by
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hτ
  simpa using lt_of_lt_of_le hd (by simpa using hrad)

/-- A fixed point of `T` close to a base point with `fb(0) ≈ 1` yields the Feigenbaum function. -/
theorem feigenbaum_of_fixed {f : X} (h : Hyp fb r) (hf : ‖f - fb‖ ≤ r) (hT : T f = f)
    (hc : |evl (-2 / 5) fb - 1| ≤ 1 / 100)
    (hrange : ∀ t : ℝ, -2 / 5 ≤ t → t ≤ 1 / 50 →
      -(evl (-2 / 5) f) ≤ evl t f ∧ evl t f ≤ evl (-2 / 5) f) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Icc (-1) 1) ∧ (∀ x, g (-x) = g x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ Icc (-1 : ℝ) 1) ∧ g 0 = 1 ∧
      g 1 = -(lam f) ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g (g (lam f * x)) = -(lam f) * g x := by
  have hs : ‖sig (lam f)‖ ≤ 1 := (h.norm_sig hf).trans (by norm_num)
  have hq : ‖qOf f‖ ≤ 1 := (h.norm_qOf hf).trans (by norm_num)
  have hl : lam f ≠ 0 := by linarith [h.lam_lo hf]
  have hFE := fun {x : ℝ} (hx : x ^ 2 ≤ 7 / 2) => functional_equation hT hs hq hl hx
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = G f 0 := ⟨_, rfl⟩
  have ec : c = evl (-2 / 5) f := by rw [hcdef]; unfold G; norm_num
  have hc' : |c - 1| ≤ 2 / 100 := by
    have ht : |(-2 / 5 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
    have e := ec
    have h1 : |evl (-2 / 5) f - evl (-2 / 5) fb| ≤ r := by
      rw [← evl_sub_eq ht]
      exact (abs_evl_le ht _).trans hf
    have h2 := abs_sub_le (evl (-2 / 5) f) (evl (-2 / 5) fb) 1
    rw [e]
    have := h.r1
    have : r ≤ 1 / 100 := this.trans (by norm_num)
    linarith
  have hcb := abs_le.mp hc'
  have hc0 : c ≠ 0 := by linarith [hcb.1]
  have hcx : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → (c * x) ^ 2 ≤ 7 / 2 := by
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hc2 : c ^ 2 ≤ 2 := by nlinarith [hcb.1, hcb.2]
    rw [mul_pow]
    nlinarith [sq_nonneg x, sq_nonneg c]
  have hcpos : 0 < c := by linarith [hcb.1]
  refine ⟨fun x => G f (c * x) / c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hτ : |(2 / 5 : ℝ) * ((c * x) ^ 2 - 1)| < 1 := by
      have h1 := hcx x hx
      have h0 : 0 ≤ (c * x) ^ 2 := sq_nonneg _
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hc2 : c ^ 2 ≤ 2 := by nlinarith [hcb.1, hcb.2]
      have h2 : (c * x) ^ 2 ≤ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x, sq_nonneg c]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have ha := analyticAt_evl f hτ
    have hin : AnalyticAt ℝ (fun y : ℝ => (2 / 5 : ℝ) * ((c * y) ^ 2 - 1)) x := by fun_prop
    have hcomp := AnalyticAt.comp (g := fun s => evl s f)
      (f := fun y : ℝ => (2 / 5 : ℝ) * ((c * y) ^ 2 - 1)) ha hin
    exact hcomp.div_const
  · intro x
    simp only [G]
    congr 3
    ring
  · intro x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hc2 : c ^ 2 ≤ 21 / 20 := by nlinarith [hcb.1, hcb.2]
    have h2 : (c * x) ^ 2 ≤ 21 / 20 := by rw [mul_pow]; nlinarith [sq_nonneg x, sq_nonneg c]
    have h0 : 0 ≤ (c * x) ^ 2 := sq_nonneg _
    obtain ⟨r1, r2⟩ := hrange ((2 / 5) * ((c * x) ^ 2 - 1)) (by linarith) (by linarith)
    rw [← ec] at r1 r2
    have eG : G f (c * x) = evl ((2 / 5) * ((c * x) ^ 2 - 1)) f := rfl
    rw [← eG] at r1 r2
    exact ⟨by rw [le_div_iff₀ hcpos]; linarith, by rw [div_le_iff₀ hcpos]; linarith⟩
  · simp only [mul_zero]
    rw [← hcdef]
    exact div_self hc0
  · have h0 := hFE (x := 0) (by norm_num)
    rw [mul_zero, ← hcdef] at h0
    simp only [mul_one]
    rw [h0]
    field_simp
  · intro x hx
    have h1 := hFE (hcx x hx)
    have e1 : c * (lam f * x) = lam f * (c * x) := by ring
    have e2 : c * (G f (lam f * (c * x)) / c) = G f (lam f * (c * x)) := by field_simp
    simp only [e1, e2, h1]
    field_simp

end Feigenbaum
