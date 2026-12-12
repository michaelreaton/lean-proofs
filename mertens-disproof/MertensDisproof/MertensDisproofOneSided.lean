module

public import MertensDisproof.MertensDisproofLandau
public import MertensDisproof.MertensDisproofEM

@[expose] public section

/-!
# One-sided inequalities for the Mertens function

A one-sided bound `σ M(x) ≤ c √x` for all large `x` already forces the Fejér-weighted sum over
the zeros to satisfy `σ Re S(y) ≤ c`.  The step from a one-sided bound to convergence of the
transform on `Re s > 1/2` is Landau's theorem (`landau`), which needs `ζ` to have no zero on the
real segment `(1/2, 1)`; we get that from the first-order Euler–Maclaurin formula.

* `ingham_mertens_one_sided`: the inequality.
* `mertens_frequently_gt`, `mertens_frequently_lt`: large positive and large negative values of
  `M(x) / √x` from one value of the exponential sum each.
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-! ### `ζ` has no zero on the real segment `(1/2, 1)` -/

theorem betaB_one : betaB 1 = 3 / 2 := by
  unfold betaB
  rw [Finset.sum_range_succ, Finset.sum_range_one, bernoulli_zero, bernoulli_one]
  norm_num [abs_of_pos]

theorem zeta_real_ne_zero {x : ℝ} (h1 : 1 / 2 < x) (h2 : x < 1) : riemannZeta (x : ℂ) ≠ 0 := by
  intro h0
  have hx0 : 0 < x := by linarith
  have hs1 : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at this
    linarith
  have hb := zeta_EM_bound (N := 1) (M := 1) le_rfl le_rfl (s := (x : ℂ))
    (by rw [Complex.ofReal_re]; norm_num; linarith) hs1
  have hL : riemannZeta (x : ℂ) - EMmain 1 1 (x : ℂ) = ((-(1 / (x - 1) + 1 / 2) : ℝ) : ℂ) := by
    rw [h0]
    simp [EMmain]
  rw [hL, Complex.norm_real, Real.norm_eq_abs, abs_neg, betaB_one, Finset.prod_range_one] at hb
  simp only [Nat.cast_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, Nat.factorial_one,
    Nat.cast_one, div_one, Real.one_rpow, Complex.ofReal_re, add_sub_cancel_right,
    abs_of_pos hx0] at hb
  have hx3 : x * (3 / 2 * (1 / x)) = 3 / 2 := by field_simp
  rw [hx3] at hb
  have hlt : 1 / (x - 1) < -2 := by
    rw [div_lt_iff_of_neg (by linarith)]
    linarith
  have := (abs_le.mp hb).1
  linarith

theorem zeta1_real_ne_zero {x : ℝ} (hx : 1 / 2 < x) : zeta1 (x : ℂ) ≠ 0 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · have h1 : (x : ℂ) ≠ 1 := by
      intro h'
      have := congrArg Complex.re h'
      rw [Complex.ofReal_re, Complex.one_re] at this
      linarith
    rw [zeta1_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (zeta_real_ne_zero hx h)
  · simp [zeta1]
  · have h1 : (x : ℂ) ≠ 1 := by
      intro h'
      have := congrArg Complex.re h'
      rw [Complex.ofReal_re, Complex.one_re] at this
      linarith
    rw [zeta1_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      (riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.ofReal_re]; exact h))

/-! ### The transform identity on a half-plane, in product form -/

theorem product_identity_halfplane {α : ℝ} {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F {s : ℂ | α < s.re}) {c σ : ℂ}
    (hid : ∀ s : ℂ, 1 < s.re → α < s.re → F s = c / (s - 1 / 2) - σ / (s * riemannZeta s))
    {s : ℂ} (hs : α < s.re) :
    s * zeta1 s * (c - (s - 1 / 2) * F s) = σ * (s - 1) * (s - 1 / 2) := by
  set Ω : Set ℂ := {s : ℂ | α < s.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt α).isPreconnected
  set L : ℂ → ℂ := fun z => z * zeta1 z * (c - (z - 1 / 2) * F z) with hL
  set R : ℂ → ℂ := fun z => σ * (z - 1) * (z - 1 / 2) with hR
  have hLd : DifferentiableOn ℂ L Ω := by
    refine ((differentiableOn_id.mul zeta1_differentiable.differentiableOn).mul ?_)
    exact (differentiableOn_const c).sub (((differentiableOn_id.sub_const (1 / 2))).mul hFd)
  have hRd : DifferentiableOn ℂ R Ω := by
    simp only [hR]; fun_prop
  set z0 : ℂ := ((max α 1 + 1 : ℝ) : ℂ) with hz0
  have hz0Ω : z0 ∈ Ω := by
    show α < z0.re
    rw [hz0, Complex.ofReal_re]
    linarith [le_max_left α 1]
  have hev : L =ᶠ[𝓝 z0] R := by
    have ho : IsOpen {z : ℂ | max α 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : z0 ∈ {z : ℂ | max α 1 < z.re} := by
      show max α 1 < z0.re
      rw [hz0, Complex.ofReal_re]
      linarith
    filter_upwards [ho.mem_nhds hmem] with z hz
    have hzm : max α 1 < z.re := hz
    have hz' : (1 : ℝ) < z.re := lt_of_le_of_lt (le_max_right α 1) hzm
    have hzα : α < z.re := lt_of_le_of_lt (le_max_left α 1) hzm
    have hz1 : z ≠ 1 := by
      rintro rfl
      rw [Complex.one_re] at hz'
      exact lt_irrefl _ hz'
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz'
    have hz0' : z ≠ 0 := by
      rintro rfl
      rw [Complex.zero_re] at hz'
      linarith
    have hzh : z - 1 / 2 ≠ 0 := by
      intro h
      have : z.re = 1 / 2 := by
        have := congrArg Complex.re (sub_eq_zero.mp h); simpa using this
      linarith
    have e1 : (z - 1 / 2) * (c / (z - 1 / 2)) = c := mul_div_cancel₀ _ hzh
    have e2 : z * riemannZeta z * (σ / (z * riemannZeta z)) = σ :=
      mul_div_cancel₀ _ (mul_ne_zero hz0' hζ)
    simp only [hL, hR, zeta1_of_ne hz1, hid z hz' hzα]
    linear_combination (-(z * (z - 1) * riemannZeta z)) * e1 + (z - 1) * (z - 1 / 2) * e2
  have heq := (hLd.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hΩo) hΩc hz0Ω hev
  exact heq hs

/-! ### The function to which Landau's theorem is applied -/

/-- `c - σ M(e^u) e^{-u/2} + B e^{-u}`. -/
noncomputable def afun (c σ B : ℝ) (u : ℝ) : ℝ := c - σ * mfun u + B * Real.exp (-u)

theorem measurable_afun (c σ B : ℝ) : Measurable (afun c σ B) :=
  (measurable_const.sub (measurable_mfun.const_mul σ)).add
    ((Real.continuous_exp.measurable.comp measurable_neg).const_mul B)

theorem abs_mfun_le_exp {u : ℝ} (hu : 0 ≤ u) : |mfun u| ≤ Real.exp (u / 2) := by
  unfold mfun
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_mertens_le (x := Real.exp u) (Real.exp_pos u).le
  have _ := hu
  calc |(mertens (Real.exp u) : ℝ)| * Real.exp (-(u / 2))
      ≤ Real.exp u * Real.exp (-(u / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring

theorem afun_integrable_of_half_lt (c σ B : ℝ) {ε : ℝ} (hε : 1 / 2 < ε) :
    IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0) := by
  have h1 := (integrableOn_rexp_neg (lt_trans (by norm_num) hε)).const_mul (|c| + |B|)
  have h2 := (integrableOn_rexp_neg (sub_pos.mpr hε)).const_mul |σ|
  have hm : Measurable fun u : ℝ => afun c σ B u * Real.exp (-(ε * u)) :=
    (measurable_afun c σ B).mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-(ε * u))).measurable
  refine Integrable.mono' (h1.add h2) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  have hm1 := abs_mfun_le_exp hu'.le
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE := Real.exp_pos (-(ε * u))
  have ha : |afun c σ B u| ≤ |c| + |B| + |σ| * Real.exp (u / 2) := by
    unfold afun
    have a1 := abs_add_le (c - σ * mfun u) (B * Real.exp (-u))
    have a2 := abs_sub c (σ * mfun u)
    have a3 : |σ * mfun u| ≤ |σ| * Real.exp (u / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
    have a4 : |B * Real.exp (-u)| ≤ |B| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) he1
    linarith
  have e : Real.exp (u / 2) * Real.exp (-(ε * u)) = Real.exp (-((ε - 1 / 2) * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  show ‖afun c σ B u * Real.exp (-(ε * u))‖ ≤
    (|c| + |B|) * Real.exp (-(ε * u)) + |σ| * Real.exp (-((ε - 1 / 2) * u))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE]
  calc |afun c σ B u| * Real.exp (-(ε * u))
      ≤ (|c| + |B| + |σ| * Real.exp (u / 2)) * Real.exp (-(ε * u)) :=
        mul_le_mul_of_nonneg_right ha hE.le
    _ = (|c| + |B|) * Real.exp (-(ε * u)) + |σ| * Real.exp (-((ε - 1 / 2) * u)) := by
        rw [← e]; ring

theorem integral_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ => cexp (-(w * u))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), cexp (-(w * u)) = 1 / w := by
  have hre : (-w).re < 0 := by simpa using hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hw
    exact lt_irrefl _ hw
  have e : (fun u : ℝ => cexp (-(w * u))) = fun u : ℝ => cexp (-w * u) := by
    funext u; rw [neg_mul]
  rw [e]
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp

/-- The transform of `afun` on `Re w > 1/2`. -/
theorem lap_afun (c σ B : ℝ) {w : ℂ} (hw : 1 / 2 < w.re) :
    lapn (afun c σ B) 0 w =
      c / w - σ / ((1 / 2 + w) * riemannZeta (1 / 2 + w)) + B / (w + 1) := by
  have hw0 : 0 < w.re := lt_trans (by norm_num) hw
  have hw1 : 0 < (w + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hmi : ∀ ε : ℝ, 1 / 2 < ε → IntegrableOn (fun u => mfun u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    refine (afun_integrable_of_half_lt 0 (-1) 0 hε).congr (Eventually.of_forall fun u => ?_)
    show afun 0 (-1) 0 u * Real.exp (-(ε * u)) = mfun u * Real.exp (-(ε * u))
    unfold afun; ring
  have hmf : IntegrableOn (fun u : ℝ => (mfun u : ℂ) * cexp (-(w * u))) (Ioi 0) := by
    have := lapn_integrable measurable_mfun hmi 0 hw
    simpa using this
  have hI1 : Integrable (fun u : ℝ => (c : ℂ) * cexp (-(w * u)))
      (volume.restrict (Ioi (0 : ℝ))) := (integral_cexp_neg hw0).1.const_mul _
  have hI2 : Integrable (fun u : ℝ => (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))))
      (volume.restrict (Ioi (0 : ℝ))) := hmf.const_mul _
  have hI3 : Integrable (fun u : ℝ => (B : ℂ) * cexp (-((w + 1) * u)))
      (volume.restrict (Ioi (0 : ℝ))) := (integral_cexp_neg hw1).1.const_mul _
  have hfun : ∀ u : ℝ, ((afun c σ B u : ℝ) : ℂ) * cexp (-(w * u)) =
      (c : ℂ) * cexp (-(w * u)) - (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) +
        (B : ℂ) * cexp (-((w + 1) * u)) := by
    intro u
    have e : cexp (-((w + 1) * u)) = cexp (-(u : ℂ)) * cexp (-(w * u)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e]; unfold afun; push_cast; ring
  have s1 : ∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
      (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) + (B : ℂ) * cexp (-((w + 1) * u))) =
      (∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
        (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))))) +
      ∫ u in Ioi (0 : ℝ), (B : ℂ) * cexp (-((w + 1) * u)) := integral_add (hI1.sub hI2) hI3
  have s2 : ∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
      (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u)))) =
      (∫ u in Ioi (0 : ℝ), (c : ℂ) * cexp (-(w * u))) -
      ∫ u in Ioi (0 : ℝ), (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) := integral_sub hI1 hI2
  have hm := lap_mfun w
  unfold lap at hm
  rw [lapn_zero]
  unfold lap
  rw [integral_congr_ae (Eventually.of_forall hfun), s1, s2, integral_const_mul,
    integral_const_mul, integral_const_mul, (integral_cexp_neg hw0).2, (integral_cexp_neg hw1).2,
    hm, FM_of_one_lt (by rw [Complex.add_re]; norm_num; linarith)]
  ring

/-! ### Extending the half-line of convergence -/

/-- The continuation of the transform of `afun` across the real axis. -/
noncomputable def psi (c σ B : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) / w - (σ : ℂ) * (w - 1 / 2) / ((1 / 2 + w) * zeta1 (1 / 2 + w)) + (B : ℂ) / (w + 1)

theorem ne_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 ∧ (1 / 2 + w) ≠ 0 ∧ w + 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [Complex.zero_re] at hw
    exact lt_irrefl _ hw
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem psi_differentiableAt (c σ B : ℝ) {w : ℂ} (hw : 0 < w.re) (hz : zeta1 (1 / 2 + w) ≠ 0) :
    DifferentiableAt ℂ (psi c σ B) w := by
  obtain ⟨n1, n2, n3⟩ := ne_of_re_pos hw
  have hzd : DifferentiableAt ℂ (fun w : ℂ => zeta1 (1 / 2 + w)) w :=
    DifferentiableAt.comp (g := zeta1) (f := fun w : ℂ => 1 / 2 + w) w
      (zeta1_differentiable (1 / 2 + w)) (by fun_prop)
  generalize hZ : (fun w : ℂ => zeta1 (1 / 2 + w)) = Zf at hzd
  have hz' : Zf w ≠ 0 := by rw [← hZ]; exact hz
  have e : psi c σ B = fun w : ℂ =>
      (c : ℂ) / w - (σ : ℂ) * (w - 1 / 2) / ((1 / 2 + w) * Zf w) + (B : ℂ) / (w + 1) := by
    funext v; rw [← hZ]; rfl
  rw [e]
  have dnum : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) * (w - 1 / 2)) w := by fun_prop
  have dlin : DifferentiableAt ℂ (fun w : ℂ => 1 / 2 + w) w := by fun_prop
  have dw1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) w := by fun_prop
  have d1 : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) / w) w := by
    fun_prop (disch := assumption)
  have d2 : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) * (w - 1 / 2) / ((1 / 2 + w) * Zf w)) w :=
    dnum.div (dlin.mul hzd) (mul_ne_zero n2 hz')
  have d3 : DifferentiableAt ℂ (fun w : ℂ => (B : ℂ) / (w + 1)) w := by
    fun_prop (disch := assumption)
  exact (d1.sub d2).add d3

/-- Where the transform of `afun` converges it equals `psi`. -/
theorem psi_eq_lapn {c σ B ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0))
    {w : ℂ} (hw0 : 0 < w.re) (hwre : ε₁ < w.re) (hwz : zeta1 (1 / 2 + w) ≠ 0) :
    psi c σ B w = lapn (afun c σ B) 0 w := by
  have hg := measurable_afun c σ B
  obtain ⟨n1, n2, n3⟩ := ne_of_re_pos hw0
  have hF : DifferentiableOn ℂ
      (fun s : ℂ => lapn (afun c σ B) 0 (s - 1 / 2) - (B : ℂ) / (s + 1 / 2))
      {s : ℂ | 1 / 2 + ε₁ < s.re} := by
    intro s hs
    have hs' : 1 / 2 + ε₁ < s.re := hs
    have h1 : ε₁ < (s - 1 / 2).re := by
      rw [Complex.sub_re]; norm_num; linarith
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => lapn (afun c σ B) 0 (s - 1 / 2)) s :=
      DifferentiableAt.comp (g := lapn (afun c σ B) 0) (f := fun s : ℂ => s - 1 / 2) s
        (lapn_hasDerivAt hg hint 0 h1).differentiableAt (by fun_prop)
    have hn : s + 1 / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have dw1 : DifferentiableAt ℂ (fun s : ℂ => s + 1 / 2) s := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun s : ℂ => (B : ℂ) / (s + 1 / 2)) s := by
      fun_prop (disch := assumption)
    exact (hd1.sub hd2).differentiableWithinAt
  have hid : ∀ s : ℂ, 1 < s.re → 1 / 2 + ε₁ < s.re →
      lapn (afun c σ B) 0 (s - 1 / 2) - (B : ℂ) / (s + 1 / 2) =
        (c : ℂ) / (s - 1 / 2) - (σ : ℂ) / (s * riemannZeta s) := by
    intro s hs _
    rw [lap_afun c σ B (w := s - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)]
    have e1 : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
    have e2 : s - 1 / 2 + 1 = s + 1 / 2 := by ring
    rw [e1, e2]
    ring
  have hP := product_identity_halfplane hF hid (s := 1 / 2 + w)
    (by rw [Complex.add_re]; norm_num; linarith)
  have e1 : (1 / 2 : ℂ) + w - 1 / 2 = w := by ring
  have e2 : (1 / 2 : ℂ) + w + 1 / 2 = w + 1 := by ring
  have e3 : (1 / 2 : ℂ) + w - 1 = w - 1 / 2 := by ring
  simp only [e1, e2, e3] at hP
  have hZ : (1 / 2 + w) * zeta1 (1 / 2 + w) ≠ 0 := mul_ne_zero n2 hwz
  unfold psi
  generalize (1 / 2 + w) * zeta1 (1 / 2 + w) = Z at hP hZ ⊢
  generalize lapn (afun c σ B) 0 w = Lw at hP ⊢
  have h1 : (c : ℂ) - w * (Lw - (B : ℂ) / (w + 1)) = (σ : ℂ) * (w - 1 / 2) * w / Z := by
    rw [eq_div_iff hZ]
    linear_combination hP
  have h2 : Lw = ((c : ℂ) - (σ : ℂ) * (w - 1 / 2) * w / Z) / w + (B : ℂ) / (w + 1) := by
    rw [← h1]
    field_simp
    ring
  rw [h2]
  field_simp

theorem afun_step {c σ B : ℝ} (hpos : ∀ u, 0 < u → 0 ≤ afun c σ B u) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0)) :
    ∃ b, b < ε₁ ∧ IntegrableOn (fun u => afun c σ B u * Real.exp (-(b * u))) (Ioi 0) := by
  have hg := measurable_afun c σ B
  -- a disc about `1/2 + ε₁` free of zeros of `zeta1`
  have hz1 : zeta1 ((1 / 2 + ε₁ : ℝ) : ℂ) ≠ 0 := zeta1_real_ne_zero (by linarith)
  obtain ⟨r₀, hr₀, hr₀z⟩ := Metric.eventually_nhds_iff_ball.mp
    (zeta1_differentiable.continuous.continuousAt.eventually_ne hz1)
  set r : ℝ := min r₀ ε₁ with hr
  have hrpos : 0 < r := lt_min hr₀ hε₁
  have hrε : r ≤ ε₁ := min_le_right _ _
  have hball : ∀ w ∈ Metric.ball (ε₁ : ℂ) r, 0 < w.re ∧ zeta1 (1 / 2 + w) ≠ 0 := by
    intro w hw
    have hd : ‖w - ε₁‖ < r := by simpa [dist_eq_norm] using hw
    constructor
    · have h1 : |w.re - ε₁| < r := by
        have := (Complex.abs_re_le_norm (w - ε₁)).trans_lt hd
        simpa using this
      have := (abs_lt.mp h1).1
      linarith
    · apply hr₀z
      rw [Metric.mem_ball, dist_eq_norm]
      have e : (1 / 2 + w) - ((1 / 2 + ε₁ : ℝ) : ℂ) = w - ε₁ := by push_cast; ring
      rw [e]
      exact hd.trans_le (min_le_left _ _)
  have hd4 : dist ((ε₁ + r / 4 : ℝ) : ℂ) (ε₁ : ℂ) = r / 4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos (by linarith)]
  refine ⟨ε₁ - r / 8, by linarith, ?_⟩
  refine landau_step hg hpos hint (p := ε₁ + r / 4) (ρ := r / 2) (b := ε₁ - r / 8)
    (by linarith) (by linarith) (by linarith) (Ψ := psi c σ B) ?_ ?_
  · intro w hw
    have hw' : w ∈ Metric.ball (ε₁ : ℂ) r := by
      rw [Metric.mem_ball] at hw ⊢
      have := dist_triangle w ((ε₁ + r / 4 : ℝ) : ℂ) (ε₁ : ℂ)
      linarith
    exact (psi_differentiableAt c σ B (hball w hw').1 (hball w hw').2).differentiableWithinAt
  · have ho : IsOpen (Metric.ball (ε₁ : ℂ) r ∩ {w : ℂ | ε₁ < w.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : ((ε₁ + r / 4 : ℝ) : ℂ) ∈ Metric.ball (ε₁ : ℂ) r ∩ {w : ℂ | ε₁ < w.re} := by
      constructor
      · rw [Metric.mem_ball, hd4]; linarith
      · show ε₁ < ((ε₁ + r / 4 : ℝ) : ℂ).re
        rw [Complex.ofReal_re]; linarith
    filter_upwards [ho.mem_nhds hmem] with w hw
    exact psi_eq_lapn hε₁ hint (hball w hw.1).1 hw.2 (hball w hw.1).2

/-! ### The one-sided inequality -/

/-- **Ingham's inequality from a one-sided bound.** If `σ M(x) ≤ c √x` for all `x ≥ x0`, then
`σ Re S(y) ≤ c k(0)` for the weighted sum `S` over a complete list of simple zeros up to height
`T`, for every band kernel `k` and every real `y`.  No two-sided bound is assumed. -/
theorem ingham_mertens_one_sided {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) {c x0 σ : ℝ} (hσ : σ ≠ 0) (hx0 : 1 ≤ x0)
    (hH : ∀ x : ℝ, x0 ≤ x → σ * (mertens x : ℝ) ≤ c * √x) (y : ℝ) :
    σ * (Ssum k Q y).re ≤ c * k 0 := by
  have hx0pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0
  set u0 : ℝ := Real.log x0 with hu0
  have hu0nn : 0 ≤ u0 := Real.log_nonneg hx0
  have hpos0 : ∀ u : ℝ, u0 ≤ u → 0 ≤ c - σ * mfun u := by
    intro u hu
    have hxu : x0 ≤ Real.exp u := (Real.log_le_iff_le_exp hx0pos).mp hu
    have h1 := hH (Real.exp u) hxu
    rw [← Real.exp_half] at h1
    have h2 : σ * mfun u ≤ c := by
      rw [mfun, ← mul_assoc]
      calc σ * (mertens (Real.exp u) : ℝ) * Real.exp (-(u / 2))
          ≤ c * Real.exp (u / 2) * Real.exp (-(u / 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = c := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  -- make the integrand nonnegative on all of `(0, ∞)`
  set B : ℝ := (|c| + |σ| * Real.exp u0) * Real.exp u0 with hB
  have hBnn : 0 ≤ B := by positivity
  have hposB : ∀ u, 0 < u → 0 ≤ afun c σ B u := by
    intro u hu
    unfold afun
    rcases le_or_gt u0 u with h | h
    · have := hpos0 u h
      have : 0 ≤ B * Real.exp (-u) := mul_nonneg hBnn (Real.exp_pos _).le
      linarith
    · have h1 := abs_mfun_le_exp hu.le
      have h2 : Real.exp (u / 2) ≤ Real.exp u0 := Real.exp_le_exp.mpr (by linarith)
      have h3 : |σ * mfun u| ≤ |σ| * Real.exp u0 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      have h4 : |c| + |σ| * Real.exp u0 ≤ B * Real.exp (-u) := by
        rw [hB, mul_assoc, ← Real.exp_add]
        have h5 : 1 ≤ Real.exp (u0 + -u) := Real.one_le_exp (by linarith)
        have hnn : 0 ≤ |c| + |σ| * Real.exp u0 := by positivity
        nlinarith
      have h6 := neg_abs_le c
      have h7 := (abs_le.mp h3).2
      linarith
  -- Landau's theorem
  have hintB := landau (measurable_afun c σ B) hposB (ε₀ := 1 / 2) (by norm_num)
    (fun ε hε => afun_integrable_of_half_lt c σ B hε) (fun ε₁ h1 h2 => afun_step hposB h1 h2)
  have hint : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun u => (c - σ * mfun u) * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    have h1 := hintB ε hε
    have h2 : IntegrableOn (fun u : ℝ => B * Real.exp (-((ε + 1) * u))) (Ioi 0) :=
      (integrableOn_rexp_neg (by linarith)).const_mul B
    refine (h1.sub h2).congr (Eventually.of_forall fun u => ?_)
    show afun c σ B u * Real.exp (-(ε * u)) - B * Real.exp (-((ε + 1) * u)) =
      (c - σ * mfun u) * Real.exp (-(ε * u))
    have e : Real.exp (-((ε + 1) * u)) = Real.exp (-u) * Real.exp (-(ε * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; unfold afun; ring
  have hint0 : ∀ ε, 0 < ε →
      IntegrableOn (fun u => afun c σ 0 u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    refine (hint ε hε).congr (Eventually.of_forall fun u => ?_)
    show (c - σ * mfun u) * Real.exp (-(ε * u)) = afun c σ 0 u * Real.exp (-(ε * u))
    unfold afun; ring
  -- the transform of `c - σ m` is holomorphic on `Re s > 1/2`
  set F : ℂ → ℂ := fun s => lapn (afun c σ 0) 0 (s - 1 / 2) with hF
  have hFd : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs' : 1 / 2 < s.re := hs
    have h1 : (0 : ℝ) < (s - 1 / 2).re := by
      rw [Complex.sub_re]; norm_num; linarith
    exact (DifferentiableAt.comp (g := lapn (afun c σ 0) 0) (f := fun s : ℂ => s - 1 / 2) s
      (lapn_hasDerivAt (measurable_afun c σ 0) hint0 0 h1).differentiableAt
      (by fun_prop)).differentiableWithinAt
  have hFid : ∀ s : ℂ, 1 < s.re →
      F s = (c : ℂ) / (s - 1 / 2) - (σ : ℂ) / (s * riemannZeta s) := by
    intro s hs
    simp only [hF]
    rw [lap_afun c σ 0 (w := s - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)]
    have e1 : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
    rw [e1]
    simp
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := fun s hs hs1 =>
    (mellin_identity_extend hFd hσc hFid hs hs1).1
  have ha : (fun u : ℝ => ((afun c σ 0 u : ℝ) : ℂ)) = fun u : ℝ => ((c - σ * mfun u : ℝ) : ℂ) := by
    funext u; unfold afun; simp
  refine ingham_core hK hQ hRH hu0nn hpos0 hint ?_ y
  intro ε hε _ t _
  have hs : 1 / 2 < ((1 / 2 : ℂ) + ε - I * t).re := by rw [line_re]; linarith
  have hs1 : ((1 / 2 : ℂ) + ε - I * t) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [line_re, Complex.one_re] at h'
    linarith
  have h := (mellin_identity_extend hFd hσc hFid hs hs1).2
  have e : (1 / 2 : ℂ) + ε - I * t - 1 / 2 = ε - I * t := by ring
  simp only [hF] at h
  rw [e, lapn_zero, ha] at h
  exact h

/-- Large positive values of `M(x) / √x`, from one value of the exponential sum. -/
theorem mertens_frequently_gt {T : ℝ} (hT : 0 < T) {Q : Finset ℝ} (hQ : ZeroSet T Q) {c y : ℝ}
    (hy : c < (Ssum (tri T) Q y).re) : ∃ᶠ x : ℝ in atTop, c * √x < (mertens x : ℝ) := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  have := ingham_mertens_one_sided (fejer_bandKernel hT) hQ (σ := 1) (c := c) one_ne_zero
    (le_max_right X 1)
    (fun x hx => by rw [one_mul]; exact not_lt.mp (hX x ((le_max_left X 1).trans hx))) y
  rw [tri_zero, mul_one, one_mul] at this
  linarith

/-- Large negative values of `M(x) / √x`, from one value of the exponential sum. -/
theorem mertens_frequently_lt {T : ℝ} (hT : 0 < T) {Q : Finset ℝ} (hQ : ZeroSet T Q) {c y : ℝ}
    (hy : (Ssum (tri T) Q y).re < c) : ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < c * √x := by
  intro h
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  have := ingham_mertens_one_sided (fejer_bandKernel hT) hQ (σ := -1) (c := -c) (by norm_num)
    (le_max_right X 1)
    (fun x hx => by
      have := not_lt.mp (hX x ((le_max_left X 1).trans hx))
      linarith) y
  rw [tri_zero, mul_one] at this
  linarith

end MertensDisproof
