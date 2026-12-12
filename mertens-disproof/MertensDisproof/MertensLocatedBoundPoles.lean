module

public import MertensDisproof.MertensLocatedBoundContour

@[expose] public section

/-!
# The pole part of the spectral mean

On `Re s = 1/2 + a`, the principal part `res γ / (s - ρ_γ)` is the Laplace transform of
`res γ · e^{iγu}` at `w = a - it`, so its Fejér-weighted spectral mean is the damped kernel
integral `Pint (fejer T) γ a Y` (Fubini, exact).  It differs from the undamped value
`tri T γ · e^{iγY}` by at most `2aY + 6/(π T Y)`: the damping costs `1 - e^{-au} ≤ 2aY` on
`(0, 2Y]`, and both kernel tails (`u > 2Y`, `u ≤ 0`) are `O(1/(TY))` because the Fejér kernel is
`O(1/(T u²))`.
-/

namespace MertensDisproof.MertensLocatedBound

open Complex MeasureTheory Set Filter Topology MertensDisproof

/-- `∫_{u > c} K ≤ 2 / (π T c)` for the Fejér kernel. -/
theorem fejer_tail_le {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∫ x in Ioi c, fejer T x ≤ 2 / (Real.pi * T) * c⁻¹ := by
  have hpow : IntegrableOn (fun x : ℝ => 2 / (Real.pi * T) * x ^ (-2 : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  calc ∫ x in Ioi c, fejer T x ≤ ∫ x in Ioi c, 2 / (Real.pi * T) * x ^ (-2 : ℝ) := by
        refine setIntegral_mono_on (fejer_integrable hT).integrableOn hpow measurableSet_Ioi
          fun x hx => ?_
        have hx0 : 0 < x := hc.trans hx
        refine (fejer_le_inv_sq hT hx0.ne').trans_eq ?_
        rw [Real.rpow_neg hx0.le, Real.rpow_two, div_eq_mul_inv]
    _ = 2 / (Real.pi * T) * c⁻¹ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
        congr 1
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        ring

theorem fejer_total {T : ℝ} (hT : 0 < T) (Y : ℝ) : ∫ u : ℝ, fejer T (u - Y) = 1 := by
  have hK := fejer_bandKernel hT
  have hh := hK.K_inv 0
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, tri_zero] at hh
  rw [integral_sub_right_eq_self (fejer T) Y]
  exact_mod_cast (by rwa [integral_complex_ofReal] at hh : (↑(∫ u : ℝ, fejer T u) : ℂ) = 1)

/-- The Fejér spectral mean of one principal part is the damped kernel integral. -/
theorem pole_mean_eq {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (γ Y : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * Y)) *
        (1 / ((1 / 2 + (a - I * t)) - rho γ)) = Pint (fejer T) γ a Y := by
  have hF := fubini_kernel (fejer_bandKernel hT) (a := eexp γ) (ε := a)
    (integrableOn_eexp_damp ha γ) Y
  have hI : ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * Y)) *
        (1 / ((1 / 2 + (a - I * t)) - rho γ)) =
      ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * Y)) * lap (eexp γ) (a - I * t) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hre : (0 : ℝ) < ((a : ℂ) - I * t).re := by simpa using ha
    have e : (1 / 2 + ((a : ℂ) - I * t)) - rho γ = ((a : ℂ) - I * t) - I * γ := by
      simp only [rho]; ring
    show _ = _ * lap (eexp γ) ((a : ℂ) - I * t)
    rw [lap_eexp γ hre, e]
  rw [hI]
  exact hF.symm

/-- Damping and the two kernel tails. -/
theorem pint_sub_le {T a Y : ℝ} (hT : 0 < T) (ha : 0 < a) (hY : 0 < Y) (γ : ℝ) :
    ‖Pint (fejer T) γ a Y - eexp γ Y * tri T γ‖ ≤ 2 * a * Y + 6 / (Real.pi * T * Y) := by
  set K := fejer T with hKdef
  have hK := fejer_bandKernel hT
  have hKi : Integrable (fun u : ℝ => K (u - Y)) := (fejer_integrable hT).comp_sub_right Y
  have hKic : Integrable (fun u : ℝ => ((K (u - Y) : ℝ) : ℂ)) := hKi.ofReal
  have hKn : ∀ u, 0 ≤ K (u - Y) := fun u => fejer_nonneg hT _
  -- the two integrands
  have hi1 : IntegrableOn (fun u : ℝ => eexp γ u * damp a u * (K (u - Y) : ℂ)) (Ioi 0) := by
    have hc : Continuous fun u : ℝ => eexp γ u * damp a u := by
      simp only [eexp, damp]; fun_prop
    refine (hKic.integrableOn (s := Ioi 0)).bdd_mul (c := 1) hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    simp only [eexp, damp, norm_mul, norm_cexp_I_mul_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < u from hu])
  have hi0 : IntegrableOn (fun u : ℝ => eexp γ u * (K (u - Y) : ℂ)) (Ioi 0) := by
    have hc : Continuous fun u : ℝ => eexp γ u := by simp only [eexp]; fun_prop
    refine (hKic.integrableOn (s := Ioi 0)).bdd_mul (c := 1) hc.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => le_of_eq (norm_eexp γ u)
  -- the majorant
  set g : ℝ → ℝ := fun u => 2 * a * Y * K (u - Y) +
    (Ioi (2 * Y)).indicator (fun u => 8 / (Real.pi * T) * u ^ (-2 : ℝ)) u with hg
  have hgi : IntegrableOn g (Ioi 0) := by
    refine ((hKi.const_mul (2 * a * Y)).integrableOn).add ?_
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi]
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity : (0 : ℝ) < 2 * Y)).const_mul
      (8 / (Real.pi * T))).mono_measure ?_
    exact Measure.restrict_mono_measure (Measure.restrict_le_self) _ |>.trans le_rfl
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖eexp γ u * damp a u * (K (u - Y) : ℂ) - eexp γ u * (K (u - Y) : ℂ)‖ ≤ g u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have e : eexp γ u * damp a u * (K (u - Y) : ℂ) - eexp γ u * (K (u - Y) : ℂ) =
        eexp γ u * (((Real.exp (-(a * u)) - 1) * K (u - Y) : ℝ) : ℂ) := by
      simp only [damp]; push_cast; ring
    have hexp1 : Real.exp (-(a * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (-(a * u)) - 1 ≤ 0 := by linarith
    rw [e, norm_mul, norm_eexp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hKn u), abs_of_nonpos hexp2]
    have hlin : 1 - a * u ≤ Real.exp (-(a * u)) := by
      have := Real.add_one_le_exp (-(a * u)); linarith
    by_cases h2 : u ≤ 2 * Y
    · have hind : (Ioi (2 * Y)).indicator (fun u => 8 / (Real.pi * T) * u ^ (-2 : ℝ)) u = 0 :=
        indicator_of_notMem (by simpa using h2) _
      simp only [hg, hind, add_zero]
      have : -(Real.exp (-(a * u)) - 1) ≤ 2 * a * Y := by nlinarith
      exact mul_le_mul_of_nonneg_right this (hKn u)
    · push_neg at h2
      have hind : (Ioi (2 * Y)).indicator (fun u => 8 / (Real.pi * T) * u ^ (-2 : ℝ)) u =
          8 / (Real.pi * T) * u ^ (-2 : ℝ) := indicator_of_mem (by simpa using h2) _
      simp only [hg, hind]
      have hle1 : -(Real.exp (-(a * u)) - 1) ≤ 1 := by linarith [Real.exp_pos (-(a * u))]
      have huY : u / 2 ≤ u - Y := by linarith
      have huY0 : 0 < u - Y := by linarith
      have hKb : K (u - Y) ≤ 8 / (Real.pi * T) * u ^ (-2 : ℝ) := by
        refine (fejer_le_inv_sq hT huY0.ne').trans ?_
        rw [Real.rpow_neg hu0.le, Real.rpow_two]
        have hpT : 0 < Real.pi * T := by positivity
        have hsq : (u / 2) ^ 2 ≤ (u - Y) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) huY 2
        calc 2 / (Real.pi * T) / (u - Y) ^ 2 ≤ 2 / (Real.pi * T) / (u / 2) ^ 2 := by
              gcongr
          _ = 8 / (Real.pi * T) * (u ^ 2)⁻¹ := by field_simp; ring
      have h0 : 0 ≤ 2 * a * Y * K (u - Y) := by
        have := hKn u; positivity
      calc -(Real.exp (-(a * u)) - 1) * K (u - Y) ≤ 1 * K (u - Y) :=
            mul_le_mul_of_nonneg_right hle1 (hKn u)
        _ ≤ _ := by linarith
  have hdiff : ‖Pint K γ a Y - Pint0 K γ Y‖ ≤ ∫ u in Ioi (0 : ℝ), g u := by
    unfold Pint Pint0
    rw [← integral_sub hi1 hi0]
    exact norm_integral_le_of_norm_le hgi
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpt))
  have hgint : ∫ u in Ioi (0 : ℝ), g u ≤ 2 * a * Y + 8 / (Real.pi * T) * (2 * Y)⁻¹ := by
    simp only [hg]
    rw [integral_add ((hKi.const_mul (2 * a * Y)).integrableOn) ?_, integral_const_mul,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
    · have h1 : ∫ u in Ioi (0 : ℝ), K (u - Y) ≤ 1 := by
        rw [← fejer_total hT Y]
        exact setIntegral_le_integral hKi (ae_of_all _ hKn)
      have hmax : max 0 (2 * Y) = 2 * Y := max_eq_right (by linarith)
      rw [hmax, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      have : 2 * a * Y * ∫ u in Ioi (0 : ℝ), K (u - Y) ≤ 2 * a * Y * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    · rw [integrable_indicator_iff measurableSet_Ioi]
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity : (0 : ℝ) < 2 * Y)).const_mul
        (8 / (Real.pi * T))).mono_measure ?_
      exact Measure.restrict_mono_measure (Measure.restrict_le_self) _ |>.trans le_rfl
  have htail : tailK K Y ≤ 2 / (Real.pi * T) * Y⁻¹ := by
    unfold tailK
    rw [← integral_comp_neg_Ioi]
    simp only [hKdef, fejer_neg]
    exact fejer_tail_le hT hY
  have hlim := exp_kernel_limit hK γ Y
  have e : Pint K γ a Y - eexp γ Y * tri T γ =
      (Pint K γ a Y - Pint0 K γ Y) + (Pint0 K γ Y - cexp (I * γ * Y) * tri T γ) := by
    simp only [eexp]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hlim' : ‖Pint0 K γ Y - cexp (I * γ * Y) * tri T γ‖ ≤ tailK K Y := hlim
  have hpTY : 0 < Real.pi * T * Y := by positivity
  have e2 : 8 / (Real.pi * T) * (2 * Y)⁻¹ + 2 / (Real.pi * T) * Y⁻¹ = 6 / (Real.pi * T * Y) := by
    field_simp; ring
  linarith

/-- `Phi` is continuous along the shifted line wherever `ζ` does not vanish there. -/
theorem Phi_line_continuousOn {Q : Finset ℝ} {T a : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 4)
    (hline : ∀ t ∈ Icc (-T) T, riemannZeta (1 / 2 + (a - I * t)) ≠ 0) :
    ContinuousOn (fun t : ℝ => Phi Q (1 / 2 + (a - I * t))) (Icc (-T) T) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  have hs : Continuous fun t : ℝ => (1 / 2 : ℂ) + (a - I * t) := by fun_prop
  have hre : ((1 / 2 : ℂ) + (a - I * t)).re = 1 / 2 + a := by simp
  have hnp : ∀ γ ∈ Q, (1 / 2 : ℂ) + (a - I * t) ≠ rho γ := by
    intro γ _ h
    have := congrArg Complex.re h
    rw [hre, rho_re] at this
    linarith
  have h0 : (1 / 2 : ℂ) + (a - I * t) ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  have h1 : (1 / 2 : ℂ) + (a - I * t) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  exact ContinuousAt.comp (g := Phi Q)
    (Phi_differentiableAt h0 h1 (hline t ht) hnp).continuousAt hs.continuousAt

/-- The spectral mean of `1/(s ζ(s))` on `Re s = 1/2 + a` is at least the exponential sum over
the zeros, minus the pole errors and the regular part. -/
theorem spectral_lower {Q : Finset ℝ} {T a Y R E : ℝ} (hT : 0 < T) (ha : 0 < a)
    (ha4 : a ≤ 1 / 4) (hY : 0 < Y)
    (hline : ∀ t ∈ Icc (-T) T, riemannZeta (1 / 2 + (a - I * t)) ≠ 0)
    (hres : ∑ γ ∈ Q, ‖res γ‖ ≤ R)
    (hreg : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (-(I * t * Y)) *
        Phi Q (1 / 2 + (a - I * t))‖ ≤ E) :
    (Ssum (tri T) Q Y).re - R * (2 * a * Y + 6 / (Real.pi * T * Y)) - E ≤
      (spectralMean T Y (fun t =>
        let s : ℂ := 1 / 2 + (a - I * t)
        1 / (s * riemannZeta s))).re := by
  set W : ℝ → ℂ := fun t => (tri T t : ℂ) * cexp (-(I * t * Y)) with hW
  set s : ℝ → ℂ := fun t => 1 / 2 + (a - I * t) with hs
  have hWc : Continuous W := (continuous_ofReal.comp (tri_continuous T)).mul (by fun_prop)
  have hsr : ∀ t, (s t).re = 1 / 2 + a := fun t => by simp [hs]
  have hpne : ∀ γ t, s t - rho γ ≠ 0 := by
    intro γ t h
    have := congrArg Complex.re h
    rw [sub_re, hsr, rho_re, zero_re] at this
    linarith
  have hPhi : IntegrableOn (fun t => W t * Phi Q (s t)) (Icc (-T) T) :=
    (hWc.continuousOn.mul (Phi_line_continuousOn ha ha4 hline)).integrableOn_Icc
  have hpole : ∀ γ ∈ Q, IntegrableOn (fun t => W t * (1 / (s t - rho γ))) (Icc (-T) T) := by
    intro γ _
    have hc : Continuous fun t => (s t - rho γ)⁻¹ :=
      (by fun_prop : Continuous fun t => s t - rho γ).inv₀ (hpne γ)
    simpa only [one_div] using (hWc.fun_mul hc).continuousOn.integrableOn_Icc
  have hsplit : (fun t => W t * (1 / (s t * riemannZeta (s t)))) =
      fun t => W t * Phi Q (s t) + ∑ γ ∈ Q, res γ * (W t * (1 / (s t - rho γ))) := by
    funext t
    have e : 1 / (s t * riemannZeta (s t)) = Phi Q (s t) + polePart Q (s t) := by
      show _ = (1 / (s t * riemannZeta (s t)) - polePart Q (s t)) + polePart Q (s t)
      exact (sub_add_cancel _ _).symm
    rw [e, mul_add, polePart, Finset.mul_sum]
    refine congrArg (W t * Phi Q (s t) + ·) (Finset.sum_congr rfl fun γ _ => ?_)
    rw [div_eq_mul_one_div (res γ)]
    ring
  have hint : ∫ t in Icc (-T) T, W t * (1 / (s t * riemannZeta (s t))) =
      (∫ t in Icc (-T) T, W t * Phi Q (s t)) +
        ∑ γ ∈ Q, res γ * ∫ t in Icc (-T) T, W t * (1 / (s t - rho γ)) := by
    rw [hsplit, integral_add hPhi (integrable_finsetSum _ fun γ hγ => (hpole γ hγ).const_mul _),
      integral_finsetSum _ fun γ hγ => (hpole γ hγ).const_mul _]
    exact congrArg ((∫ t in Icc (-T) T, W t * Phi Q (s t)) + ·)
      (Finset.sum_congr rfl fun γ _ => integral_const_mul _ _)
  have hmean : spectralMean T Y (fun t =>
        let s : ℂ := 1 / 2 + (a - I * t)
        1 / (s * riemannZeta s)) =
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in Icc (-T) T, W t * Phi Q (s t)) +
        ∑ γ ∈ Q, res γ * Pint (fejer T) γ a Y := by
    unfold spectralMean
    change (1 / (2 * (Real.pi : ℂ))) * ∫ t in Icc (-T) T, W t * (1 / (s t * riemannZeta (s t))) = _
    rw [hint, mul_add, Finset.mul_sum]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * (∫ t in Icc (-T) T, W t * Phi Q (s t)) + ·)
      (Finset.sum_congr rfl fun γ _ => ?_)
    rw [← pole_mean_eq hT ha γ Y]
    ring
  rw [hmean, add_re]
  -- the pole sum
  have hpoles : ‖(∑ γ ∈ Q, res γ * Pint (fejer T) γ a Y) - Ssum (tri T) Q Y‖ ≤
      R * (2 * a * Y + 6 / (Real.pi * T * Y)) := by
    unfold Ssum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have herr : 0 ≤ 2 * a * Y + 6 / (Real.pi * T * Y) := by
      have := Real.pi_pos; positivity
    calc ∑ γ ∈ Q, ‖res γ * Pint (fejer T) γ a Y - (tri T γ : ℂ) * (res γ * eexp γ Y)‖
        ≤ ∑ γ ∈ Q, ‖res γ‖ * (2 * a * Y + 6 / (Real.pi * T * Y)) := by
          refine Finset.sum_le_sum fun γ _ => ?_
          have e : res γ * Pint (fejer T) γ a Y - (tri T γ : ℂ) * (res γ * eexp γ Y) =
              res γ * (Pint (fejer T) γ a Y - eexp γ Y * tri T γ) := by ring
          rw [e, norm_mul]
          exact mul_le_mul_of_nonneg_left (pint_sub_le hT ha hY γ) (norm_nonneg _)
      _ = (∑ γ ∈ Q, ‖res γ‖) * (2 * a * Y + 6 / (Real.pi * T * Y)) := by
          rw [Finset.sum_mul]
      _ ≤ R * (2 * a * Y + 6 / (Real.pi * T * Y)) := mul_le_mul_of_nonneg_right hres herr
  have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hpoles)).1
  rw [sub_re] at h1
  have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hreg)).1
  linarith

end MertensDisproof.MertensLocatedBound
