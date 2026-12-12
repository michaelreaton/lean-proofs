import Feigenbaum.FeigenbaumNormal

/-!
# The normalisation direction, and the shape of the fixed point

`EL a = G a 0` is the value at `x = 0` of the function of the coefficient sequence `a`.  The
doubling operator preserves the normalisation `G h 0 = 1`, and at the fixed point `f`

  `EL (Lfun f d) = (lam f)⁻¹ ^ 2 * EL d`   (`EL_Lfun_fixed`),

so on the whole coefficient space the derivative has the extra unstable value `α² = λ⁻²` in
the direction transverse to the normalised hyperplane, and the tangent space `ker EL` of
normalised maps is invariant.  The proof differentiates the fixed-point equation at `x = 0`:
`coef_one_eq` gives `f 1 = -5 / (4 λ)`, that is `g'(1) = -1/λ`.

Also here:

* `evl_slope_le`: on `t ∈ [-2/5, 2/5]` the function `t ↦ evl t f` has slope at most `-2`;
  hence `G f` is strictly decreasing on `[0,1]` (`G_strictAntiOn`), lies below the parabola
  `1 - (4/5) x²` (`G_le_parabola`) and has `(G f)''(0) ≤ -8/5` (`deriv_deriv_G_zero_le`);
* `G_injective`: a coefficient sequence is determined by its function on `[-1,1]`.
-/

namespace Feigenbaum

open Set Filter Topology

/-! ### The power series of a coefficient sequence -/

/-- The formal power series with the coefficients of `f`. -/
noncomputable def ser (f : X) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => f n)

theorem hasFPowerSeriesOnBall_evl (f : X) :
    HasFPowerSeriesOnBall (fun s => evl s f) (ser f) 0 1 := by
  have hrad : ((1 : NNReal) : ENNReal) ≤ (ser f).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    have : (fun n => ‖ser f n‖ * ((1 : NNReal) : ℝ) ^ n) = fun n => |f n| := by
      funext n
      simp [ser]
    rw [this]
    exact summable_abs f
  have hpos : 0 < (ser f).radius := lt_of_lt_of_le (by simp) hrad
  have hball := (ser f).hasFPowerSeriesOnBall hpos
  have hsum : (fun s => evl s f) = (ser f).sum := by
    funext s
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) (fun n => f n) s
    simp only [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] at this
    rw [ser, this]
    rfl
  rw [hsum]
  exact hball.mono (by norm_num) (by simpa using hrad)

theorem hasDerivAt_evl_zero (f : X) : HasDerivAt (fun s => evl s f) (f 1) 0 := by
  have h := (hasFPowerSeriesOnBall_evl f).hasFPowerSeriesAt.hasDerivAt
  have e : (ser f 1 fun _ => (1 : ℝ)) = f 1 := by
    rw [ser, FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  rwa [e] at h

/-- A coefficient sequence whose function vanishes for `t ∈ [-2/5, 0]` is zero. -/
theorem eq_zero_of_evl_eq_zero (a : X) (h : ∀ t : ℝ, -2 / 5 ≤ t → t ≤ 0 → evl t a = 0) :
    a = 0 := by
  have hA : AnalyticOnNhd ℝ (fun s => evl s a) (Metric.ball (0 : ℝ) 1) := by
    intro τ hτ
    refine analyticAt_evl a ?_
    simpa [Real.dist_eq] using hτ
  have hnear : ∀ᶠ z in 𝓝 (-1 / 5 : ℝ), evl z a = 0 := by
    filter_upwards [Icc_mem_nhds (a := (-2 / 5 : ℝ)) (b := 0) (by norm_num) (by norm_num)]
      with z hz
    exact h z hz.1 hz.2
  have hfreq : ∃ᶠ z in 𝓝[≠] (-1 / 5 : ℝ), (fun s => evl s a) z = 0 :=
    (hnear.filter_mono nhdsWithin_le_nhds).frequently
  have hmem : (-1 / 5 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> norm_num
  have hz := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℝ) 1).isPreconnected hmem hfreq
  have hev : (fun s => evl s a) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with z hz'
    exact hz hz'
  have hp := (hasFPowerSeriesOnBall_evl a).hasFPowerSeriesAt.eq_zero_of_eventually hev
  apply lp.ext
  funext n
  have h1 : ser a n = 0 := by rw [hp]; rfl
  have h2 := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℝ) (c := fun n => a n) n).mp h1
  simpa using h2

/-- A coefficient sequence is determined by its function on `[-1,1]`. -/
theorem G_injective {a b : X} (h : ∀ x ∈ Icc (-1 : ℝ) 1, G a x = G b x) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_evl_eq_zero (a - b) fun t ht0 ht1 => ?_)
  have ht : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnn : (0 : ℝ) ≤ 1 + 5 / 2 * t := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = Real.sqrt (1 + 5 / 2 * t) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxdef]; exact Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 1 + 5 / 2 * t := by rw [hxdef]; exact Real.sq_sqrt hnn
  have hx1 : x ≤ 1 := by nlinarith
  have hxt : (2 / 5 : ℝ) * (x ^ 2 - 1) = t := by rw [hx2]; ring
  have hG := h x ⟨by linarith, hx1⟩
  unfold G at hG
  rw [hxt] at hG
  rw [evl_sub_eq ht, hG, sub_self]

/-! ### Evaluation at `x = 0` -/

theorem abs_t0_le : |(-2 / 5 : ℝ)| ≤ 1 := by
  rw [abs_le]; constructor <;> norm_num

/-- The value at `x = 0` of the function of a coefficient sequence, as a bounded functional. -/
noncomputable def EL : X →L[ℝ] ℝ := evlL (-2 / 5) abs_t0_le

theorem G_zero (a : X) : G a 0 = evl (-2 / 5) a := by
  unfold G; norm_num

theorem EL_apply (a : X) : EL a = G a 0 := by
  rw [G_zero]; rfl

theorem abs_EL_le (a : X) : |EL a| ≤ ‖a‖ := abs_evl_le abs_t0_le a

theorem EL_one : EL 1 = 1 := evl_one _

theorem evl_sig_t0 (l : ℝ) : evl (-2 / 5) (sig l) = -2 / 5 := by
  unfold sig c1
  rw [evl_sub_eq abs_t0_le, evl_smul, evl_smul, evl_add abs_t0_le, evl_smul, evl_one, evl_w]
  ring

theorem evl_c1_t0 : evl (-2 / 5) c1 = 0 := by
  unfold c1
  rw [evl_add abs_t0_le, evl_smul, evl_one, evl_w]
  norm_num

theorem natCast_eq_smul (n : ℕ) : ((n : ℕ) : X) = (n : ℝ) • (1 : X) := by
  rw [Nat.cast_smul_eq_nsmul ℝ, nsmul_one]

theorem evl_natCast (t : ℝ) (n : ℕ) : evl t ((n : ℕ) : X) = n := by
  rw [natCast_eq_smul, evl_smul, evl_one, mul_one]

theorem evl_dsub_hasSum {t ρ : ℝ} (ht : |t| ≤ 1) (h1 : ρ < 1) {v : X} (hv : ‖v‖ ≤ ρ) (a : X) :
    HasSum (fun k : ℕ => a (k + 1) * (((k + 1 : ℕ) : ℝ) * evl t v ^ k)) (evl t (dsub a v)) := by
  have h := (dsub_hasSum h1 hv a).mapL (evlL t ht)
  refine h.congr_fun fun k => ?_
  rw [evlL_apply, evl_smul, evl_mul ht, evl_pow ht, evl_natCast]

/-- At a point where the inner series vanishes, the derivative series evaluates to the first
coefficient of the outer series. -/
theorem evl_dsub_of_zero {t ρ : ℝ} (ht : |t| ≤ 1) (h1 : ρ < 1) {v : X} (hv : ‖v‖ ≤ ρ)
    (hz : evl t v = 0) (a : X) : evl t (dsub a v) = a 1 := by
  have h := evl_dsub_hasSum ht h1 hv a
  rw [hz] at h
  have h2 : HasSum (fun k : ℕ => a (k + 1) * (((k + 1 : ℕ) : ℝ) * (0 : ℝ) ^ k)) (a 1) := by
    have h3 := hasSum_single (f := fun k : ℕ => a (k + 1) * (((k + 1 : ℕ) : ℝ) * (0 : ℝ) ^ k)) 0
      (fun k hk => by simp [hk])
    simpa using h3
  exact h.unique h2

/-- The value at `x = 0` of the derivative of the doubling operator, at a normalised point. -/
theorem evl_Lfun_t0 {f : X} {ρ : ℝ} (hρ : ρ < 1) (hs : ‖sig (lam f)‖ ≤ ρ) (hq : ‖qOf f‖ ≤ ρ)
    (hl : lam f ≠ 0) (h01 : evl (-2 / 5) f = 1) (d : X) :
    evl (-2 / 5) (Lfun f d) = -(4 / 5 * f 1 / lam f) * evl (-2 / 5) d := by
  have hs1 : ‖sig (lam f)‖ ≤ 1 := hs.trans hρ.le
  have hq1 : ‖qOf f‖ ≤ 1 := hq.trans hρ.le
  have ep : evl (-2 / 5) (pOf f) = 1 := by
    unfold pOf
    rw [evl_subst abs_t0_le hs1, evl_sig_t0, h01]
  have eq : evl (-2 / 5) (qOf f) = 0 := by
    unfold qOf
    rw [evl_smul, evl_sub_eq abs_t0_le, evl_pow abs_t0_le, evl_one, ep]
    norm_num
  have e0 : ∀ a : X, evl 0 a = -(lam a) := by
    intro a
    rw [evl_zero]
    simp [lam, c0_apply]
  have ec : evl (-2 / 5) (cOf f) = -(lam f) := by
    unfold cOf
    rw [evl_subst abs_t0_le hq1, eq, e0]
  have eV : evl (-2 / 5) (Vfun f d) = 0 := by
    unfold Vfun
    rw [evl_smul, evl_c1_t0, mul_zero]
  have eP : evl (-2 / 5) (Pfun f d) = evl (-2 / 5) d := by
    unfold Pfun
    rw [evl_add abs_t0_le, evl_subst abs_t0_le hs1, evl_sig_t0, evl_mul abs_t0_le, eV, mul_zero,
      add_zero]
  have eQ : evl (-2 / 5) (Qfun f d) = 4 / 5 * evl (-2 / 5) d := by
    unfold Qfun
    rw [evl_smul, evl_mul abs_t0_le, ep, eP, one_mul]
  have eC : evl (-2 / 5) (Cfun f d) = -(lam d) + f 1 * (4 / 5 * evl (-2 / 5) d) := by
    unfold Cfun
    rw [evl_add abs_t0_le, evl_subst abs_t0_le hq1, eq, e0, evl_mul abs_t0_le,
      evl_dsub_of_zero abs_t0_le hρ hq eq, eQ]
  unfold Lfun
  rw [evl_sub_eq abs_t0_le, evl_smul, evl_smul, ec, eC]
  field_simp
  ring

/-! ### The slope of the function -/

/-- On `[-2/5, 2/5]` (in the variable `t`) the function of a point of the ball decreases with
slope at most `-2`. -/
theorem evl_slope_le {fbL : List ℚ} {r : ℝ} {f : X} (hf : ‖f - ev fbL‖ ≤ r)
    (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) {s t : ℝ} (hs : |s| ≤ 2 / 5) (ht : |t| ≤ 2 / 5)
    (hst : s ≤ t) : evl t f - evl s f ≤ -2 * (t - s) := by
  have htQ : |t| ≤ ((2 / 5 : ℚ) : ℝ) := by push_cast; exact ht
  have hsQ : |s| ≤ ((2 / 5 : ℚ) : ℝ) := by push_cast; exact hs
  have split : ∀ τ : ℝ, |τ| ≤ 1 → evl τ f = pev fbL τ + evl τ (f - ev fbL) := by
    intro τ hτ
    rw [← evl_ev hτ, ← evl_add hτ]
    congr 1; abel
  have e1 := split t (ht.trans (by norm_num))
  have e2 := split s (hs.trans (by norm_num))
  have hsub := pev_sub t s fbL
  have hδ := abs_evl_sub_evl_le ht hs (f - ev fbL)
  have hD := abs_pD_sub_le htQ hsQ fbL
  have hE' : ((2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) : ℚ) : ℝ)
      ≤ (E : ℝ) := castLe hE
  have hup' : ((fbL.getD 1 0 : ℚ) : ℝ) + E + 1 / 10 ^ 5 ≤ -2 := by
    have h := castLe hup; push_cast at h; exact h
  have hDb := (abs_le.mp (hD.trans hE')).2
  have hh0 : 0 ≤ t - s := by linarith
  have hδ' : evl t (f - ev fbL) - evl s (f - ev fbL) ≤ 1 / 10 ^ 5 * (t - s) := by
    have h1 := (le_abs_self _).trans hδ
    rw [abs_of_nonneg hh0] at h1
    have h2 : ‖f - ev fbL‖ * (5 / 3 * (t - s)) ≤ 1 / 10 ^ 6 * (5 / 3 * (t - s)) :=
      mul_le_mul_of_nonneg_right (hf.trans hr) (mul_nonneg (by norm_num) hh0)
    linarith
  have key : evl t f - evl s f
      = (t - s) * pD t s fbL + (evl t (f - ev fbL) - evl s (f - ev fbL)) := by
    rw [e1, e2, ← hsub]; ring
  rw [key]
  have p1 : (t - s) * pD t s fbL ≤ (t - s) * (((fbL.getD 1 0 : ℚ) : ℝ) + E) :=
    mul_le_mul_of_nonneg_left (by linarith) hh0
  have p2 : 0 ≤ (t - s) * (-(((fbL.getD 1 0 : ℚ) : ℝ) + E + 1 / 10 ^ 5 + 2)) :=
    mul_nonneg hh0 (by linarith)
  linarith

/-- A derivative is bounded by a one-sided bound on the slopes. -/
theorem deriv_le_of_slope {F : ℝ → ℝ} {F' c τ ε : ℝ} (hF : HasDerivAt F F' τ) (hε : 0 < ε)
    (h : ∀ t, τ < t → t < τ + ε → F t - F τ ≤ c * (t - τ)) : F' ≤ c := by
  refine le_of_tendsto hF.tendsto_slope_zero_right ?_
  have hlt : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt, self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  have h1 := h (τ + u) (by linarith) (by linarith)
  have e : τ + u - τ = u := by ring
  rw [e] at h1
  rw [smul_eq_mul, inv_mul_le_iff₀ hu0']
  linarith

/-! ### The second derivative at the critical point -/

/-- The chain rule with the inner function and the base point given explicitly (so that
unification never has to compare real numerals). -/
theorem hasDerivAt_comp_at {F : ℝ → ℝ} (h : ℝ → ℝ) {a b x y : ℝ} (hF : HasDerivAt F a y)
    (hh : HasDerivAt h b x) (hy : h x = y) : HasDerivAt (fun t => F (h t)) (a * b) x := by
  subst hy
  exact hF.comp x hh

theorem hasDerivAt_arg (x : ℝ) :
    HasDerivAt (fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1)) (4 / 5 * x) x := by
  have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h := (h0.sub_const 1).const_mul (2 / 5 : ℝ)
  convert h using 1
  ring

/-- For `F` analytic on `(-1, 1)`: the second derivative at `0` of `x ↦ F ((2/5)(x² - 1))` is
`(4/5) F'(-2/5)`. -/
theorem deriv_deriv_comp_arg {F : ℝ → ℝ} (hF : ∀ τ : ℝ, |τ| < 1 → AnalyticAt ℝ F τ) :
    deriv (deriv fun x : ℝ => F (2 / 5 * (x ^ 2 - 1))) 0 = 4 / 5 * deriv F (-2 / 5) := by
  have hG : ∀ x : ℝ, |x| < 1 → HasDerivAt (fun x : ℝ => F (2 / 5 * (x ^ 2 - 1)))
      (deriv F (2 / 5 * (x ^ 2 - 1)) * (4 / 5 * x)) x := by
    intro x hx
    have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
    have hin : |(2 / 5 : ℝ) * (x ^ 2 - 1)| < 1 :=
      abs_lt.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩
    exact hasDerivAt_comp_at (fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1))
      (hF _ hin).differentiableAt.hasDerivAt (hasDerivAt_arg x) rfl
  have hev : deriv (fun x : ℝ => F (2 / 5 * (x ^ 2 - 1)))
      =ᶠ[𝓝 0] fun x => deriv F (2 / 5 * (x ^ 2 - 1)) * (4 / 5 * x) := by
    filter_upwards [Ioo_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with x hx
    exact (hG x (abs_lt.mpr ⟨hx.1, hx.2⟩)).deriv
  rw [hev.deriv_eq]
  have h0 : (2 / 5 : ℝ) * ((0 : ℝ) ^ 2 - 1) = -2 / 5 := by norm_num
  have hlt : |(2 / 5 : ℝ) * ((0 : ℝ) ^ 2 - 1)| < 1 := by
    rw [h0, abs_lt]; constructor <;> norm_num
  have hc := hasDerivAt_comp_at (fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1))
    (hF _ hlt).deriv.differentiableAt.hasDerivAt (hasDerivAt_arg 0) rfl
  have hB : HasDerivAt (fun x : ℝ => (4 / 5 : ℝ) * x) (4 / 5) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 / 5 : ℝ)
  have hprod : HasDerivAt (fun x : ℝ => deriv F (2 / 5 * (x ^ 2 - 1)) * (4 / 5 * x))
      (4 / 5 * deriv F (-2 / 5)) 0 := by
    convert hc.mul hB using 1
    simp only [h0]
    ring
  exact hprod.deriv

/-- `(G f)''(0) = (4/5) F'(-2/5)`, where `F t = evl t f`. -/
theorem deriv_deriv_G_zero (f : X) :
    deriv (deriv (G f)) 0 = 4 / 5 * deriv (fun s => evl s f) (-2 / 5) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => evl s f := ⟨_, rfl⟩
  have hG : G f = fun x : ℝ => F (2 / 5 * (x ^ 2 - 1)) := by rw [hF]; rfl
  rw [hG, ← hF]
  exact deriv_deriv_comp_arg fun τ hτ => by rw [hF]; exact analyticAt_evl f hτ

/-! ### The fixed point: slope, first coefficient, and the normalisation eigenvalue -/

/-- The fixed-point equation in the variable `t`. -/
theorem fixed_point_eq_t {f : X} (hs : ‖sig (lam f)‖ ≤ 1) (hq : ‖qOf f‖ ≤ 1) (hl : lam f ≠ 0)
    (hT : T f = f) {t : ℝ} (ht : |t| ≤ 1) :
    evl (2 / 5 * (evl (lam f ^ 2 * (2 / 5 + t) - 2 / 5) f ^ 2 - 1)) f = -(lam f) * evl t f := by
  have hc : cOf f = (-(lam f)) • f := by
    have h : (-(lam f)⁻¹) • cOf f = f := hT
    have h2 : (-(lam f)) • ((-(lam f)⁻¹) • cOf f) = (-(lam f)) • f := by rw [h]
    rw [smul_smul] at h2
    have e : -(lam f) * -(lam f)⁻¹ = 1 := by field_simp
    rwa [e, one_smul] at h2
  have e1 : evl t (sig (lam f)) = lam f ^ 2 * (2 / 5 + t) - 2 / 5 := by
    unfold sig c1
    rw [evl_sub_eq ht, evl_smul, evl_smul, evl_add ht, evl_smul, evl_one, evl_w]
    ring
  have e2 : evl t (pOf f) = evl (lam f ^ 2 * (2 / 5 + t) - 2 / 5) f := by
    unfold pOf
    rw [evl_subst ht hs, e1]
  have e3 : evl t (qOf f) = 2 / 5 * (evl (lam f ^ 2 * (2 / 5 + t) - 2 / 5) f ^ 2 - 1) := by
    unfold qOf
    rw [evl_smul, evl_sub_eq ht, evl_pow ht, evl_one, e2]
  have e4 : evl t (cOf f)
      = evl (2 / 5 * (evl (lam f ^ 2 * (2 / 5 + t) - 2 / 5) f ^ 2 - 1)) f := by
    unfold cOf
    rw [evl_subst ht hq, e3]
  rw [← e4, hc, evl_smul]

/-- The chain rule at `x = 0` for a solution of the fixed-point equation in the variable `t`. -/
theorem fixed_point_deriv {F : ℝ → ℝ} {l d0 a1 : ℝ} (hd0 : HasDerivAt F d0 (-2 / 5))
    (h0 : HasDerivAt F a1 0) (h01 : F (-2 / 5) = 1)
    (hfun : ∀ t : ℝ, |t| ≤ 1 → F (2 / 5 * (F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1)) = -l * F t) :
    a1 * (4 / 5 * (d0 * l ^ 2)) = -l * d0 := by
  have hσ0 : l ^ 2 * (2 / 5 + (-2 / 5 : ℝ)) - 2 / 5 = -2 / 5 := by ring
  have hσ : HasDerivAt (fun t : ℝ => l ^ 2 * (2 / 5 + t) - 2 / 5) (l ^ 2) (-2 / 5) := by
    have h := (((hasDerivAt_id (-2 / 5 : ℝ)).const_add (2 / 5 : ℝ)).const_mul
      (l ^ 2)).sub_const (2 / 5 : ℝ)
    simpa using h
  have h1 : HasDerivAt (fun t : ℝ => F (l ^ 2 * (2 / 5 + t) - 2 / 5)) (d0 * l ^ 2) (-2 / 5) := by
    exact hasDerivAt_comp_at (fun t : ℝ => l ^ 2 * (2 / 5 + t) - 2 / 5) hd0 hσ hσ0
  have hval : F (l ^ 2 * (2 / 5 + (-2 / 5 : ℝ)) - 2 / 5) = 1 := by rw [hσ0, h01]
  have h2 : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * (F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1))
      (4 / 5 * (d0 * l ^ 2)) (-2 / 5) := by
    have hp : HasDerivAt (fun t : ℝ => F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2)
        (2 * (d0 * l ^ 2)) (-2 / 5) := by
      have h := h1.pow 2
      simp only [hval] at h
      convert h using 1
      norm_num
    have h := (hp.sub_const 1).const_mul (2 / 5 : ℝ)
    convert h using 1
    ring
  have hq0 : (2 / 5 : ℝ) * (F (l ^ 2 * (2 / 5 + (-2 / 5 : ℝ)) - 2 / 5) ^ 2 - 1) = 0 := by
    rw [hval]; norm_num
  have h3 : HasDerivAt (fun t : ℝ => F (2 / 5 * (F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1)))
      (a1 * (4 / 5 * (d0 * l ^ 2))) (-2 / 5) := by
    exact hasDerivAt_comp_at
      (fun t : ℝ => (2 / 5 : ℝ) * (F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1)) h0 h2 hq0
  have h4 : HasDerivAt (fun t : ℝ => -l * F t) (-l * d0) (-2 / 5) := hd0.const_mul _
  have hev : (fun t : ℝ => F (2 / 5 * (F (l ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1)))
      =ᶠ[𝓝 (-2 / 5)] fun t => -l * F t := by
    filter_upwards [Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with t ht
    exact hfun t (abs_le.mpr ⟨ht.1, ht.2⟩)
  exact h3.unique (h4.congr_of_eventuallyEq hev)

/-- Differentiating the fixed-point equation at `x = 0`: the first Taylor coefficient of the
fixed point is `-5 / (4 λ)`, that is `g'(1) = -1/λ`. -/
theorem coef_one_eq {f : X} (hs : ‖sig (lam f)‖ ≤ 1) (hq : ‖qOf f‖ ≤ 1) (hl : lam f ≠ 0)
    (hT : T f = f) (h01 : evl (-2 / 5) f = 1) (hd : deriv (fun s => evl s f) (-2 / 5) ≠ 0) :
    f 1 = -(5 / (4 * lam f)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => evl s f := ⟨_, rfl⟩
  obtain ⟨d0, hd0def⟩ : ∃ d0 : ℝ, d0 = deriv F (-2 / 5) := ⟨_, rfl⟩
  rw [← hF, ← hd0def] at hd
  have hlt : |(-2 / 5 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hd0 : HasDerivAt F d0 (-2 / 5) := by
    rw [hd0def, hF]
    exact (analyticAt_evl f hlt).differentiableAt.hasDerivAt
  have h0 : HasDerivAt F (f 1) 0 := by rw [hF]; exact hasDerivAt_evl_zero f
  have h01' : F (-2 / 5) = 1 := by rw [hF]; exact h01
  have hfun : ∀ t : ℝ, |t| ≤ 1 →
      F (2 / 5 * (F (lam f ^ 2 * (2 / 5 + t) - 2 / 5) ^ 2 - 1)) = -(lam f) * F t := by
    intro t ht
    rw [hF]
    exact fixed_point_eq_t hs hq hl hT ht
  have huniq := fixed_point_deriv hd0 h0 h01' hfun
  have h5 : d0 * lam f * (f 1 * (4 / 5) * lam f + 1) = 0 := by linear_combination huniq
  have h6 : f 1 * (4 / 5) * lam f + 1 = 0 :=
    (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hd hl)
  field_simp
  linarith

section Ball

variable {fbL : List ℚ} {r : ℝ} {f : X}

/-- The slope of the fixed point at `x = 0` (in the variable `t`) is at most `-2`. -/
theorem deriv_evl_t0_le (hf : ‖f - ev fbL‖ ≤ r) (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) :
    deriv (fun s => evl s f) (-2 / 5) ≤ -2 := by
  have hlt : |(-2 / 5 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hd0 := (analyticAt_evl f hlt).differentiableAt.hasDerivAt
  refine deriv_le_of_slope hd0 (ε := 4 / 5) (by norm_num) fun t h1 h2 => ?_
  exact evl_slope_le hf hr E hE hup (by rw [abs_le]; constructor <;> norm_num)
    (abs_le.mpr ⟨by linarith, by linarith⟩) h1.le

/-- `(G f)''(0) ≤ -8/5`: the critical point at `0` is a nondegenerate maximum. -/
theorem deriv_deriv_G_zero_le (hf : ‖f - ev fbL‖ ≤ r) (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) : deriv (deriv (G f)) 0 ≤ -8 / 5 := by
  rw [deriv_deriv_G_zero]
  have := deriv_evl_t0_le hf hr E hE hup
  linarith

/-- The function of a point of the ball is strictly decreasing on `[0,1]`. -/
theorem G_strictAntiOn (hf : ‖f - ev fbL‖ ≤ r) (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) : StrictAntiOn (G f) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx2 : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have h := evl_slope_le hf hr E hE hup (s := 2 / 5 * (x ^ 2 - 1)) (t := 2 / 5 * (y ^ 2 - 1))
    (abs_le.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩)
    (abs_le.mpr ⟨by nlinarith [sq_nonneg y], by linarith⟩) (by linarith)
  unfold G
  linarith

/-- The function of a point of the ball lies below a parabola through its value at `0`. -/
theorem G_le_parabola (hf : ‖f - ev fbL‖ ≤ r) (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    G f x ≤ G f 0 - 4 / 5 * x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h := evl_slope_le hf hr E hE hup (s := -2 / 5) (t := 2 / 5 * (x ^ 2 - 1))
    (by rw [abs_le]; constructor <;> norm_num)
    (abs_le.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩) (by nlinarith [sq_nonneg x])
  rw [G_zero]
  unfold G
  linarith

/-- **The normalisation direction.**  At a fixed point `f` of `T` in the ball, the value at
`x = 0` is multiplied by `λ⁻² = α²` under the derivative of the doubling operator. -/
theorem EL_Lfun_fixed (hH : Hyp (ev fbL) r) (hf : ‖f - ev fbL‖ ≤ r) (hT : T f = f)
    (hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ -2) (d : X) :
    EL (Lfun f d) = (lam f)⁻¹ ^ 2 * EL d := by
  have hs : ‖sig (lam f)‖ ≤ 7 / 10 := (hH.norm_sig hf).trans (by norm_num)
  have hq : ‖qOf f‖ ≤ 7 / 10 := hH.norm_qOf hf
  have hl : lam f ≠ 0 := by linarith [hH.lam_lo hf]
  have h01 : evl (-2 / 5) f = 1 := by
    rw [← G_zero]; exact G_zero_eq_one hH hf hT hc E hE hup
  have hd : deriv (fun s => evl s f) (-2 / 5) ≠ 0 := by
    have := deriv_evl_t0_le hf hH.r1 E hE hup
    intro h0
    rw [h0] at this
    norm_num at this
  have h1 := coef_one_eq (hs.trans (by norm_num)) (hq.trans (by norm_num)) hl hT h01 hd
  have h2 := evl_Lfun_t0 (by norm_num : (7 / 10 : ℝ) < 1) hs hq hl h01 d
  change evl (-2 / 5) (Lfun f d) = (lam f)⁻¹ ^ 2 * evl (-2 / 5) d
  rw [h2, h1]
  field_simp

end Ball

end Feigenbaum
