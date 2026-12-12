module

public import MertensDisproof.MertensDisproofOneSided

@[expose] public section

/-!
# Stopped Fejér criterion for a located Mertens violation

If `|M(x)| ≤ √x` on `[1, e^U]`, the Laplace transform `F_U` of the stopped function
`M(e^u) e^{-u/2} 1_{u ≤ U}` is entire, its Fejér mean on `Re w = a > 0` is at most `1` by
positivity, and on `Re w = a` it differs from `1/(s ζ(s))` (`s = 1/2 + w`) by at most
`(5U+1)^(1-a) (10 e^{-U/2})^a · L`, where `L` bounds `|(s+1)^3 / (s ζ₁(s))|` on that line
(three-lines theorem; the only division by zeta is on that line).
-/

namespace MertensDisproof.MertensLocatedBound

open Complex MertensDisproof

/-- A bounded factor for Hadamard three-lines on the finite Mertens Laplace transform. -/
theorem norm_regularized_zeta_factor_le_five {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖s * zeta1 s / (s + 1) ^ 3‖ ≤ 5 := by
  by_cases h1 : s = 1
  · subst s
    norm_num [zeta1]
  let D := ‖s + 1‖
  have hD : 1 ≤ D := by
    have h := Complex.abs_re_le_norm (s + 1)
    simp only [add_re, one_re] at h
    rw [abs_of_nonneg (by linarith)] at h
    dsimp [D]
    linarith
  have hsD : ‖s‖ ≤ D := by
    dsimp [D]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith only [hs]
  have hsubD : ‖s - 1‖ ≤ D := by
    dsimp [D]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im, sub_zero]
    nlinarith only [hs]
  have hEM := zeta_EM_bound (N := 1) (M := 1) (by norm_num) (by norm_num)
    (s := s) (by push_cast; linarith) h1
  simp [EMmain, betaB_one] at hEM
  let R := riemannZeta s - (1 / (s - 1) + 1 / 2)
  have hR : ‖R‖ ≤ 3 * ‖s‖ := by
    calc ‖R‖ ≤ ‖s‖ * (3 / 2 * (s.re)⁻¹) := by simpa only [R, one_div] using hEM
      _ ≤ ‖s‖ * 3 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < s.re)]
        linarith
      _ = _ := mul_comm _ _
  have hz : zeta1 s = 1 + (s - 1) * (1 / 2 + R) := by
    rw [zeta1_of_ne h1]
    dsimp [R]
    have hn : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp
    ring
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hbound : ‖zeta1 s‖ ≤ 1 + D * (1 / 2 + 3 * D) := by
    rw [hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    have h := (norm_add_le (1 / 2 : ℂ) R).trans (add_le_add hhalf.le
      (hR.trans (mul_le_mul_of_nonneg_left hsD (by norm_num))))
    exact add_le_add le_rfl (mul_le_mul hsubD h (norm_nonneg _) (by positivity))
  have hDsq : 1 + D * (1 / 2 + 3 * D) ≤ 5 * D ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ D)
    nlinarith only [h, hD]
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by change 0 < D ^ 3; positivity)]
  have he := mul_le_mul hsD (hbound.trans hDsq) (norm_nonneg _) (by positivity : 0 ≤ D)
  convert he using 1
  ring


open MeasureTheory Set Filter Complex.HadamardThreeLines

def FiniteMertensBound (U : ℝ) : Prop :=
  ∀ u ∈ Ioc 0 U, |mfun u| ≤ 1

noncomputable def stoppedMertens (U u : ℝ) : ℝ := (Iic U).indicator mfun u

noncomputable def truncatedLap (U : ℝ) (w : ℂ) : ℂ :=
  lap (fun u => (stoppedMertens U u : ℂ)) w

theorem truncatedLap_integral (U : ℝ) (w : ℂ) :
    truncatedLap U w = ∫ u in Ioc (0 : ℝ) U, (mfun u : ℂ) * cexp (-(w * u)) := by
  unfold truncatedLap lap stoppedMertens
  have h (u : ℝ) : ((((Iic U).indicator mfun u : ℝ) : ℂ) * cexp (-(w * u))) =
      (Iic U).indicator (fun v : ℝ => (mfun v : ℂ) * cexp (-(w * v))) u := by
    by_cases hu : u ∈ Iic U <;> simp [hu]
  simp_rw [h, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

theorem truncatedLap_differentiable {U : ℝ} (hM : FiniteMertensBound U) :
    Differentiable ℂ (truncatedLap U) := by
  intro w
  have hm : Measurable (stoppedMertens U) := measurable_mfun.indicator measurableSet_Iic
  have hh (a : ℝ) (_ : w.re - 1 < a) :
      IntegrableOn (fun u => stoppedMertens U u * Real.exp (-(a * u))) (Ioi 0) := by
    have he (u : ℝ) : stoppedMertens U u * Real.exp (-(a * u)) =
        (Iic U).indicator (fun v : ℝ => mfun v * Real.exp (-(a * v))) u := by
      by_cases hu : u ∈ Iic U <;> simp [stoppedMertens, hu]
    simp_rw [he, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet]
    rw [inter_comm, Ioi_inter_Iic]
    have hdom : IntegrableOn (fun _ : ℝ => Real.exp (|a| * U)) (Ioc 0 U) :=
      (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine hdom.mono' (measurable_mfun.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) U) measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (hM u hu)).trans ?_
    apply Real.exp_le_exp.mpr
    rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs a) hu.1.le).trans
      (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
  have hd := (lapn_hasDerivAt hm hh 0 (by linarith)).differentiableAt
  have he : lapn (stoppedMertens U) 0 = truncatedLap U := funext fun z => lapn_zero _ z
  rwa [he] at hd

theorem truncatedLap_norm_le {U : ℝ} (hU : 0 ≤ U) (hM : FiniteMertensBound U)
    {w : ℂ} (hw : 0 ≤ w.re) : ‖truncatedLap U w‖ ≤ U := by
  rw [truncatedLap_integral]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 U) :=
    (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (norm_integral_le_of_norm_le hc ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) U) measurableSet_Ioc] with u hu
    simp only [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hM u hu)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw hu.1.le)))
  · simp [hU]

theorem truncatedLap_right_tail {U : ℝ} (hU : 0 ≤ U) {w : ℂ} (hw : w.re = 1) :
    ‖truncatedLap U w - lap (fun u => (mfun u : ℂ)) w‖ ≤ 2 * Real.exp (-(U / 2)) := by
  let f u := (mfun u : ℂ) * cexp (-(w * u))
  have hdom (u : ℝ) (hu : 0 ≤ u) : ‖f u‖ ≤ Real.exp (-(1 / 2) * u) := by
    simp only [f, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, hw, one_mul]
    refine (mul_le_mul_of_nonneg_right (abs_mfun_le_exp hu) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hi (v : ℝ) (hv : 0 ≤ v) : IntegrableOn f (Ioi v) := by
    refine (integrableOn_exp_mul_Ioi (show -(1 / 2 : ℝ) < 0 by norm_num) v).mono'
      ((measurable_ofReal.comp measurable_mfun).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi v) measurableSet_Ioi] with u hu
    exact hdom u (hv.trans (le_of_lt hu))
  have hsplit := setIntegral_union (μ := volume) (f := f)
    (Ioc_disjoint_Ioi_same (a := 0) (b := U)) measurableSet_Ioi
    ((hi 0 le_rfl).mono_set Ioc_subset_Ioi_self) (hi U hU)
  rw [Ioc_union_Ioi_eq_Ioi hU] at hsplit
  rw [truncatedLap_integral, lap]
  change ‖(∫ u in Ioc (0 : ℝ) U, f u) - (∫ u in Ioi (0 : ℝ), f u)‖ ≤ _
  rw [hsplit, sub_add_cancel_left, norm_neg]
  have ht := norm_integral_le_of_norm_le
    (integrableOn_exp_mul_Ioi (show -(1 / 2 : ℝ) < 0 by norm_num) U) (f := f)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu => hdom u (hU.trans (le_of_lt hu))))
  exact ht.trans_eq (by
    rw [integral_exp_mul_Ioi (show -(1 / 2 : ℝ) < 0 by norm_num)]
    rw [show (-(1 / 2 : ℝ)) * U = -(U / 2) by ring]
    ring)

noncomputable def normalizedError (U : ℝ) (w : ℂ) : ℂ :=
  let s := 1 / 2 + w
  (s * zeta1 s / (s + 1) ^ 3) * truncatedLap U w - (s - 1) / (s + 1) ^ 3

theorem norm_linear_factor_le_one {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖(s - 1) / (s + 1) ^ 3‖ ≤ 1 := by
  have hD := Complex.abs_re_le_norm (s + 1)
  simp only [add_re, one_re] at hD
  rw [abs_of_nonneg (by linarith)] at hD
  have h1 : 1 ≤ ‖s + 1‖ := by linarith
  have h := (sq_le_sq₀ (norm_nonneg (s - 1)) (norm_nonneg (s + 1))).mp (by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im, sub_zero]
    nlinarith only [hs])
  rw [norm_div, norm_pow, div_le_one (by positivity)]
  exact h.trans (le_self_pow₀ h1 (by norm_num))

/-- Quantitative analytic continuation of a stopped Möbius Laplace transform,
under a bound on the finite real interval. -/
theorem normalized_truncated_error {U : ℝ} (hU : 0 ≤ U) (hM : FiniteMertensBound U)
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    ‖normalizedError U w‖ ≤ (5 * U + 1) ^ (1 - w.re) *
      (10 * Real.exp (-(U / 2))) ^ w.re := by
  have hbase : ∀ w : ℂ, 0 ≤ w.re → ‖normalizedError U w‖ ≤ 5 * U + 1 := by
    intro z hz
    have hs : (1 / 2 : ℝ) ≤ ((1 / 2 : ℂ) + z).re := by rw [add_re]; norm_num; linarith
    unfold normalizedError
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_linear_factor_le_one hs))
    rw [norm_mul]
    exact mul_le_mul (norm_regularized_zeta_factor_le_five hs)
      (truncatedLap_norm_le hU hM hz) (norm_nonneg _) (by norm_num)
  have hright : ∀ z ∈ re ⁻¹' ({1} : Set ℝ), ‖normalizedError U z‖ ≤
      10 * Real.exp (-(U / 2)) := by
    intro z hz
    have hz : z.re = 1 := hz
    let s := (1 / 2 : ℂ) + z
    have hs : 1 < s.re := by dsimp [s]; rw [hz]; norm_num
    have hs0 : s ≠ 0 := by intro hh; norm_num [hh] at hs
    have hs1 : s ≠ 1 := by intro hh; norm_num [hh] at hs
    have hs' : (1 / 2 : ℝ) ≤ s.re := by linarith
    have hz0 := riemannZeta_ne_zero_of_one_lt_re hs
    have hidentity : (s * zeta1 s / (s + 1) ^ 3) * lap (fun u => (mfun u : ℂ)) z =
        (s - 1) / (s + 1) ^ 3 := by
      rw [lap_mfun, FM_of_one_lt hs, zeta1_of_ne hs1]
      field_simp
    have heq : normalizedError U z = (s * zeta1 s / (s + 1) ^ 3) *
        (truncatedLap U z - lap (fun u => (mfun u : ℂ)) z) := by
      unfold normalizedError
      rw [mul_sub, hidentity]
    rw [heq, norm_mul]
    exact (mul_le_mul (norm_regularized_zeta_factor_le_five hs')
      (truncatedLap_right_tail hU hz) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hd : DiffContOnCl ℂ (normalizedError U) (verticalStrip 0 1) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' : 0 ≤ z.re := by
      have hcl : closure (verticalStrip 0 1) ⊆ re ⁻¹' Ici 0 :=
        closure_minimal (fun x hx => (show 0 < x.re from hx.1).le)
          (isClosed_Ici.preimage continuous_re)
      exact hcl hz
    have hn : ((1 / 2 : ℂ) + z + 1) ≠ 0 := by
      intro e
      have hh := congrArg Complex.re e
      simp at hh
      linarith
    unfold normalizedError
    apply DifferentiableAt.differentiableWithinAt
    have hs : DifferentiableAt ℂ (fun w : ℂ => (1 / 2 : ℂ) + w) z := by fun_prop
    have hζ : DifferentiableAt ℂ (fun w : ℂ => zeta1 ((1 / 2 : ℂ) + w)) z :=
      (zeta1_differentiable _).comp z hs
    exact (((hs.mul hζ).div ((hs.add_const 1).pow 3) (pow_ne_zero _ hn)).mul
      (truncatedLap_differentiable hM z)).sub
      ((hs.sub_const 1).div ((hs.add_const 1).pow 3) (pow_ne_zero _ hn))
  have hb : BddAbove ((norm ∘ normalizedError U) '' verticalClosedStrip 0 1) := by
    refine ⟨5 * U + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbase z hz.1
  have hleft : ∀ z ∈ re ⁻¹' ({0} : Set ℝ), ‖normalizedError U z‖ ≤ 5 * U + 1 :=
    fun z hz => hbase z (show z.re = 0 from hz).ge
  simpa only [sub_zero, div_one] using
    norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) hw hd hb hleft hright



/-- Under a finite Mertens bound, the Fejér average of the truncated
Laplace transform is at most one, at an arbitrary finite damping. -/
theorem finite_fejer_le_one {T U ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hno : ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp U → |(mertens x : ℝ)| ≤ √x) (y : ℝ) :
    ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * y)) *
        lap (fun u => (((Iic U).indicator mfun u : ℝ) : ℂ)) (ε - I * t)).re ≤ 1 := by
  let f (u : ℝ) := (Iic U).indicator mfun u
  let K := fejer T
  have hK := fejer_bandKernel hT
  have hfu (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : |f u| ≤ 1 := by
    by_cases h : u ≤ U
    · unfold f
      rw [indicator_of_mem (mem_Iic.mpr h), mfun, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ha := hno (Real.exp u) (Real.one_le_exp (le_of_lt hu)) (Real.exp_le_exp.mpr h)
      rw [← Real.exp_half] at ha
      refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · unfold f
      rw [indicator_of_notMem (show u ∉ Iic U from h), abs_zero]
      norm_num
  have hf : Measurable f := measurable_mfun.indicator measurableSet_Iic
  have hfint : IntegrableOn (fun u => f u * Real.exp (-(ε * u))) (Ioi 0) := by
    refine (integrableOn_rexp_neg hε).mono' (hf.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hfu u hu)
  have hF := fubini_kernel hK (integrableOn_a_damp hfint) y
  have hnorm : ∫ u : ℝ, K (u - y) = 1 := by
    have hh := hK.K_inv 0
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, tri_zero] at hh
    rw [integral_sub_right_eq_self K y]
    exact_mod_cast (by rwa [integral_complex_ofReal] at hh :
      (↑(∫ u : ℝ, K u) : ℂ) = 1)
  have hKint : Integrable (fun u => K (u - y)) := hK.K_int.comp_sub_right y
  have hkcont : Continuous fun u => K (u - y) :=
    hK.K_cont.comp (continuous_id.sub continuous_const)
  obtain ⟨C, hC⟩ := hK.K_le
  have hi := hfint.mul_bdd (c := C) hkcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (hK.K_nonneg _)]
      exact hC _)
  have hc : (∫ u in Ioi (0 : ℝ), (f u : ℂ) * (Real.exp (-(ε * u)) : ℂ) *
      (K (u - y) : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), f u * Real.exp (-(ε * u)) * K (u - y) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by push_cast; rfl)
  rw [← hF, hc, ofReal_re]
  calc ∫ u in Ioi (0 : ℝ), f u * Real.exp (-(ε * u)) * K (u - y)
      ≤ ∫ u in Ioi (0 : ℝ), K (u - y) := by
        apply setIntegral_mono_on hi hKint.integrableOn measurableSet_Ioi
        intro u hu
        have hfu' := (le_abs_self (f u)).trans (hfu u hu)
        exact mul_le_of_le_one_left (hK.K_nonneg _)
          ((mul_le_of_le_one_left (Real.exp_pos _).le hfu').trans
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (le_of_lt hu)))))
    _ ≤ ∫ u : ℝ, K (u - y) := setIntegral_le_integral hKint
        (Filter.Eventually.of_forall fun _ => hK.K_nonneg _)
    _ = 1 := hnorm


noncomputable def spectralMean (T y : ℝ) (F : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * y)) * F t

theorem laplace_pointwise_error {U a L : ℝ} (hU : 0 ≤ U) (hM : FiniteMertensBound U)
    (ha : 0 < a) (ha' : a < 1 / 2) (t : ℝ)
    (hn : (1 / 2 + (a - I * t)) * zeta1 (1 / 2 + (a - I * t)) ≠ 0)
    (hL : ‖((1 / 2 + (a - I * t) + 1) ^ 3) /
      ((1 / 2 + (a - I * t)) * zeta1 (1 / 2 + (a - I * t)))‖ ≤ L) :
    ‖truncatedLap U (a - I * t) -
      1 / ((1 / 2 + (a - I * t)) * riemannZeta (1 / 2 + (a - I * t)))‖ ≤
      ((5 * U + 1) ^ (1 - a) * (10 * Real.exp (-(U / 2))) ^ a) * L := by
  let w : ℂ := a - I * t
  let s : ℂ := 1 / 2 + w
  have hw : w.re = a := by simp [w]
  have hs : s.re = 1 / 2 + a := by simp [s, hw]
  have h₁ : s ≠ 1 := by intro h; norm_num [h] at hs; linarith
  have hplus : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [hs] at h'
    linarith
  have hζ : s * riemannZeta s ≠ 0 := by
    intro h
    apply hn
    change s * zeta1 s = 0
    rw [zeta1_of_ne h₁, mul_left_comm, h, mul_zero]
  have he : truncatedLap U w - 1 / (s * riemannZeta s) =
      normalizedError U w * ((s + 1) ^ 3 / (s * zeta1 s)) := by
    have hsz : s * zeta1 s ≠ 0 := hn
    rw [normalizedError]
    change _ = ((s * zeta1 s / (s + 1) ^ 3) * truncatedLap U w -
      (s - 1) / (s + 1) ^ 3) * ((s + 1) ^ 3 / (s * zeta1 s))
    rw [zeta1_of_ne h₁] at hsz ⊢
    have hz : riemannZeta s ≠ 0 := right_ne_zero_of_mul hζ
    have hs0 : s ≠ 0 := left_ne_zero_of_mul hζ
    field_simp [hz, hs0, sub_ne_zero.mpr h₁]
  have hstrip : w ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ w.re ∧ w.re ≤ 1
    rw [hw]
    exact ⟨ha.le, by linarith⟩
  have herr := normalized_truncated_error hU hM hstrip
  rw [hw] at herr
  change ‖truncatedLap U w - 1 / (s * riemannZeta s)‖ ≤ _
  rw [he, norm_mul]
  exact mul_le_mul herr hL (norm_nonneg _) ((norm_nonneg _).trans herr)

/-- A finite upper-bound criterion using only the checked strip continuation,
a lower bound for regularized zeta on a small finite segment, and a spectral
mean on that segment. -/
theorem mertens_counterexample_of_stopped_fejer_certificate {T U a L y : ℝ}
    (hT : 0 < T) (hU : 0 ≤ U) (ha : 0 < a) (ha' : a < 1 / 2)
    (hlocal : ∀ t ∈ Icc (-T) T,
      let s : ℂ := 1 / 2 + (a - I * t)
      s * zeta1 s ≠ 0 ∧ ‖(s + 1) ^ 3 / (s * zeta1 s)‖ ≤ L)
    (hmargin : 1 + T / Real.pi * (((5 * U + 1) ^ (1 - a) *
        (10 * Real.exp (-(U / 2))) ^ a) * L) <
      (spectralMean T y (fun t =>
         let s : ℂ := 1 / 2 + (a - I * t)
         1 / (s * riemannZeta s))).re) :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ Real.exp U ∧ √x < |(mertens x : ℝ)| := by
  by_contra! hno
  have hM : FiniteMertensBound U := by
    intro u hu
    have h := hno (Real.exp u) (Real.one_le_exp hu.1.le) (Real.exp_le_exp.mpr hu.2)
    rw [← Real.exp_half] at h
    rw [mfun, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let s (t : ℝ) : ℂ := 1 / 2 + (a - I * t)
  let F (t : ℝ) : ℂ := 1 / (s t * riemannZeta (s t))
  let G (t : ℝ) : ℂ := truncatedLap U (a - I * t)
  let W (t : ℝ) : ℂ := (tri T t : ℂ) * cexp (-(I * t * y))
  let B := ((5 * U + 1) ^ (1 - a) * (10 * Real.exp (-(U / 2))) ^ a) * L
  have hpoint : ∀ t ∈ Icc (-T) T, ‖G t - F t‖ ≤ B :=
    fun t ht => laplace_pointwise_error hU hM ha ha' t (hlocal t ht).1 (hlocal t ht).2
  have hGc : Continuous G := (truncatedLap_differentiable hM).continuous.comp (by fun_prop)
  have hWc : Continuous W := ((Complex.continuous_ofReal.comp (tri_continuous T)).mul (by fun_prop))
  have hFc : ContinuousOn F (Icc (-T) T) := by
    have hs : Continuous s := by fun_prop
    have h1 (t : ℝ) : s t ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      simp [s] at hh
      linarith
    have hζ : ContinuousOn (fun t => riemannZeta (s t)) (Icc (-T) T) :=
      fun t _ => ((differentiableAt_riemannZeta (h1 t)).continuousAt.comp
        hs.continuousAt).continuousWithinAt
    have hn : ∀ t ∈ Icc (-T) T, s t * riemannZeta (s t) ≠ 0 := by
      intro t ht h
      apply (hlocal t ht).1
      change s t * zeta1 (s t) = 0
      rw [zeta1_of_ne (h1 t), mul_left_comm, h, mul_zero]
    have hden : ContinuousOn (fun t => s t * riemannZeta (s t)) (Icc (-T) T) :=
      hs.continuousOn.mul hζ
    exact (continuousOn_const (c := (1 : ℂ))).div hden hn
  have hF : IntegrableOn (fun t => W t * F t) (Icc (-T) T) :=
    (hWc.continuousOn.mul hFc).integrableOn_Icc
  have hG : IntegrableOn (fun t => W t * G t) (Icc (-T) T) :=
    (hWc.mul hGc).integrableOn_Icc
  have hnormW (t : ℝ) : ‖W t‖ ≤ 1 := by
    simp only [W, norm_mul, Complex.exp_neg, norm_inv, norm_cexp_I_mul_mul, inv_one,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _)]
    exact tri_le_one hT _
  have hD : ‖(∫ t in Icc (-T) T, W t * G t) - ∫ t in Icc (-T) T, W t * F t‖ ≤
      (2 * T) * B := by
    rw [← integral_sub hG hF]
    simp_rw [← mul_sub]
    have hc : IntegrableOn (fun _ : ℝ => B) (Icc (-T) T) :=
      continuous_const.integrableOn_Icc
    refine (norm_integral_le_of_norm_le hc ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hnormW t)).trans (hpoint t ht)
    · simp [hT.le] <;> ring_nf <;> simp
  have hD' : ‖spectralMean T y G - spectralMean T y F‖ ≤ T / Real.pi * B := by
    simp only [spectralMean, G, F, ← mul_sub, norm_mul, norm_one_div_two_pi]
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_
    ring
  have hmean : (spectralMean T y G).re ≤ 1 := finite_fejer_le_one hT ha hno y
  have hre := Complex.abs_re_le_norm (spectralMean T y G - spectralMean T y F)
  rw [Complex.sub_re] at hre
  have hbound := (abs_le.mp (hre.trans hD')).1
  change 1 + T / Real.pi * B < (spectralMean T y F).re at hmargin
  linarith only [hbound, hmean, hmargin]

end MertensDisproof.MertensLocatedBound
