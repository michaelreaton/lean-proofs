module

public import Mathlib

@[expose] public section

/-!
# A band-limited nonnegative kernel (Fejér) for the disproof of the Mertens conjecture

`BandKernel T k K` packages what the analytic argument needs of a kernel pair: `k` is continuous and
vanishes outside `[-T, T]`, `K ≥ 0` is integrable, `K` is the inverse Fourier transform of `k`
(written out as an explicit integral) and `k` is the Fourier transform of `K`.

The instance is the Fejér pair `k t = max 0 (1 - |t| / T)`,
`K u = (1 - cos (T u)) / (π T u²)`.
-/

namespace MertensDisproof

open Real Complex MeasureTheory Filter Topology Set
open scoped FourierTransform

/-- A kernel pair for the Ingham argument. -/
structure BandKernel (T : ℝ) (k K : ℝ → ℝ) : Prop where
  T_pos : 0 < T
  k_cont : Continuous k
  k_supp : ∀ t, T ≤ |t| → k t = 0
  K_nonneg : ∀ u, 0 ≤ K u
  K_cont : Continuous K
  K_int : Integrable K
  K_atBot : Tendsto K atBot (𝓝 0)
  K_eq : ∀ u : ℝ, (K u : ℂ) = (1 / (2 * π)) * ∫ t in Icc (-T) T, (k t : ℂ) * cexp (I * t * u)
  K_inv : ∀ γ : ℝ, ∫ u, (K u : ℂ) * cexp (I * γ * u) = k γ

/-- The triangle function. -/
noncomputable def tri (T t : ℝ) : ℝ := max 0 (1 - |t| / T)

/-- The Fejér kernel on the line, defined as a cosine transform of the triangle. -/
noncomputable def fejer (T u : ℝ) : ℝ := (1 / (2 * π)) * ∫ t, tri T t * Real.cos (t * u)

theorem tri_continuous (T : ℝ) : Continuous (tri T) := by
  unfold tri; fun_prop

theorem tri_nonneg (T t : ℝ) : 0 ≤ tri T t := le_max_left _ _

theorem tri_le_one {T : ℝ} (hT : 0 < T) (t : ℝ) : tri T t ≤ 1 := by
  unfold tri
  have : 0 ≤ |t| / T := div_nonneg (abs_nonneg t) hT.le
  exact max_le zero_le_one (by linarith)

theorem tri_supp {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : T ≤ |t|) : tri T t = 0 := by
  unfold tri
  have : 1 ≤ |t| / T := by rw [le_div_iff₀ hT]; linarith
  exact max_eq_left (by linarith)

theorem tri_neg (T t : ℝ) : tri T (-t) = tri T t := by simp [tri]

theorem tri_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) :
    tri T t = 1 - t / T := by
  unfold tri
  rw [abs_of_nonneg h0]
  have : t / T ≤ 1 := by rw [div_le_one hT]; exact h1
  exact max_eq_right (by linarith)

theorem tri_integrable {T : ℝ} (hT : 0 < T) : Integrable (tri T) := by
  have hc : HasCompactSupport (tri T) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) ?_
    intro t ht
    by_contra h
    apply ht
    apply tri_supp hT
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact (tri_continuous T).integrable_of_hasCompactSupport hc

theorem tri_cos_integrable {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable fun t => tri T t * Real.cos (t * u) := by
  refine (tri_integrable hT).mul_bdd (c := 1) (by fun_prop) ?_
  exact Eventually.of_forall fun t => by simpa using Real.abs_cos_le_one (t * u)

theorem tri_sin_integrable {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable fun t => tri T t * Real.sin (t * u) := by
  refine (tri_integrable hT).mul_bdd (c := 1) (by fun_prop) ?_
  exact Eventually.of_forall fun t => by simpa using Real.abs_sin_le_one (t * u)

/-- The sine part of the transform vanishes because the triangle is even. -/
theorem integral_tri_sin (T u : ℝ) : ∫ t, tri T t * Real.sin (t * u) = 0 := by
  have h := integral_neg_eq_self (fun t => tri T t * Real.sin (t * u)) volume
  have h2 : (fun t : ℝ => tri T (-t) * Real.sin (-t * u)) = fun t => -(tri T t * Real.sin (t * u)) := by
    funext t; rw [tri_neg, neg_mul, Real.sin_neg]; ring
  rw [h2, integral_neg] at h
  linarith

/-- The complex exponential transform of the triangle is `2π` times the Fejér kernel. -/
theorem integral_tri_cexp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t, (tri T t : ℂ) * cexp (I * t * u) = ((2 * π * fejer T u : ℝ) : ℂ) := by
  have hfun : (fun t : ℝ => (tri T t : ℂ) * cexp (I * t * u)) =
      fun t : ℝ => ((tri T t * Real.cos (t * u) : ℝ) : ℂ) + ((tri T t * Real.sin (t * u) : ℝ) : ℂ) * I := by
    funext t
    have : I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hfun, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_tri_sin]
  · unfold fejer
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h2 : 2 * π * (1 / (2 * π) * ∫ t, tri T t * Real.cos (t * u)) =
        ∫ t, tri T t * Real.cos (t * u) := by
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    rw [h2]
    simp
  · exact (tri_cos_integrable hT u).ofReal
  · exact ((tri_sin_integrable hT u).ofReal).mul_const I

theorem fejer_continuous {T : ℝ} (hT : 0 < T) : Continuous (fejer T) := by
  unfold fejer
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun t => tri T t) ?_ ?_ (tri_integrable hT) ?_
  · intro u; exact ((tri_continuous T).mul (by fun_prop)).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg T t)]
    exact mul_le_of_le_one_right (tri_nonneg T t) (Real.abs_cos_le_one _)
  · exact Eventually.of_forall fun t => by fun_prop

theorem fejer_abs_le {T : ℝ} (hT : 0 < T) (u : ℝ) : |fejer T u| ≤ (1 / (2 * π)) * ∫ t, tri T t := by
  unfold fejer
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (tri_cos_integrable hT u).norm (tri_integrable hT) fun t => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg T t)]
  exact mul_le_of_le_one_right (tri_nonneg T t) (Real.abs_cos_le_one _)

/-- Closed form of the Fejér kernel away from the origin. -/
theorem fejer_closed {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    fejer T u = (1 - Real.cos (T * u)) / (π * T * u ^ 2) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hT0 : T ≠ 0 := hT.ne'
  -- reduce to the half line by evenness
  have hG : ∀ t : ℝ, tri T t * Real.cos (t * u) =
      (fun a : ℝ => max 0 (1 - a / T) * Real.cos (a * u)) |t| := by
    intro t
    unfold tri
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · simp only [h]; rw [neg_mul, Real.cos_neg]
  have h1 : ∫ t, tri T t * Real.cos (t * u) =
      2 * ∫ a in Ioi (0 : ℝ), max 0 (1 - a / T) * Real.cos (a * u) := by
    rw [← integral_comp_abs (f := fun a : ℝ => max 0 (1 - a / T) * Real.cos (a * u))]
    exact integral_congr_ae (Eventually.of_forall hG)
  -- on `Ioi 0` the integrand is supported in `Ioc 0 T`
  have h2 : ∫ a in Ioi (0 : ℝ), max 0 (1 - a / T) * Real.cos (a * u) =
      ∫ a in (0 : ℝ)..T, (1 - a / T) * Real.cos (a * u) := by
    rw [intervalIntegral.integral_of_le hT.le]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    · have hz : ∫ a in Ioi T, max 0 (1 - a / T) * Real.cos (a * u) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
        have : 1 ≤ a / T := by rw [le_div_iff₀ hT]; linarith [mem_Ioi.mp ha]
        rw [max_eq_left (by linarith), zero_mul]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
      have : a / T ≤ 1 := by rw [div_le_one hT]; exact ha.2
      show max 0 (1 - a / T) * Real.cos (a * u) = (1 - a / T) * Real.cos (a * u)
      rw [max_eq_right (by linarith)]
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi T) volume).congr_fun
        (fun a ha => ?_)
        measurableSet_Ioi
      have : 1 ≤ a / T := by rw [le_div_iff₀ hT]; linarith [mem_Ioi.mp ha]
      show (0 : ℝ) = max 0 (1 - a / T) * Real.cos (a * u)
      rw [max_eq_left (by linarith), zero_mul]
  -- the antiderivative
  have h3 : ∫ a in (0 : ℝ)..T, (1 - a / T) * Real.cos (a * u) = (1 - Real.cos (T * u)) / (T * u ^ 2) := by
    have hderiv : ∀ a ∈ uIcc (0 : ℝ) T, HasDerivAt
        (fun a : ℝ => (1 - a / T) * Real.sin (a * u) / u - Real.cos (a * u) / (T * u ^ 2))
        ((1 - a / T) * Real.cos (a * u)) a := by
      intro a _
      have hs : HasDerivAt (fun a : ℝ => Real.sin (a * u)) (Real.cos (a * u) * u) a := by
        simpa using ((hasDerivAt_id a).mul_const u).sin
      have hc : HasDerivAt (fun a : ℝ => Real.cos (a * u)) (-Real.sin (a * u) * u) a := by
        simpa using ((hasDerivAt_id a).mul_const u).cos
      have hl : HasDerivAt (fun a : ℝ => 1 - a / T) (-(1 / T)) a := by
        simpa using ((hasDerivAt_id a).div_const T).const_sub 1
      have := ((hl.mul hs).div_const u).sub (hc.div_const (T * u ^ 2))
      convert this using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · simp only [zero_mul, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, mul_zero]
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold fejer
  rw [h1, h2, h3]
  field_simp

theorem fejer_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejer T u := by
  by_cases hu : u = 0
  · subst hu
    unfold fejer
    refine mul_nonneg (by positivity) (integral_nonneg fun t => ?_)
    simpa using tri_nonneg T t
  · rw [fejer_closed hT hu]
    have h1 : 0 ≤ 1 - Real.cos (T * u) := by linarith [Real.cos_le_one (T * u)]
    have h2 : 0 < π * T * u ^ 2 := by positivity
    exact div_nonneg h1 h2.le

theorem fejer_le_inv_sq {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    fejer T u ≤ 2 / (π * T) / u ^ 2 := by
  rw [fejer_closed hT hu]
  have h1 : 1 - Real.cos (T * u) ≤ 2 := by linarith [Real.neg_one_le_cos (T * u)]
  have h2 : 0 < π * T := by positivity
  have h3 : 0 < u ^ 2 := by positivity
  rw [div_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem fejer_integrable {T : ℝ} (hT : 0 < T) : Integrable (fejer T) := by
  set C0 := (1 / (2 * π)) * ∫ t, tri T t with hC0
  have hC0n : 0 ≤ C0 := (abs_nonneg _).trans (fejer_abs_le hT 0)
  set C := 2 * C0 + 2 * (2 / (π * T)) with hC
  have hb : ∀ u, ‖fejer T u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hT u)]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpt : 0 < 2 / (π * T) := by positivity
    by_cases h1 : |u| ≤ 1
    · have hu2 : u ^ 2 ≤ 1 := by
        have := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1); simpa using this
      have hf := (le_abs_self _).trans (fejer_abs_le hT u)
      calc fejer T u * (1 + u ^ 2) ≤ C0 * 2 := by
            refine mul_le_mul hf (by linarith) hpos.le hC0n
        _ ≤ C := by rw [hC]; nlinarith
    · have hu : u ≠ 0 := by rintro rfl; simp at h1
      rw [not_le] at h1
      have hu2 : 1 ≤ u ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg u] : -|u| ≤ 1) h1.le
        rw [sq_abs] at this; simpa using this
      have hf := fejer_le_inv_sq hT hu
      calc fejer T u * (1 + u ^ 2) ≤ 2 / (π * T) / u ^ 2 * (1 + u ^ 2) :=
            mul_le_mul_of_nonneg_right hf hpos.le
        _ = 2 / (π * T) * ((1 + u ^ 2) / u ^ 2) := by ring
        _ ≤ 2 / (π * T) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hpt.le
            rw [div_le_iff₀ (by positivity)]; linarith
        _ ≤ C := by rw [hC]; nlinarith
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (fejer_continuous hT).aestronglyMeasurable (Eventually.of_forall hb)

theorem fejer_tendsto_atBot {T : ℝ} (hT : 0 < T) : Tendsto (fejer T) atBot (𝓝 0) := by
  have hpt : 0 < 2 / (π * T) := by positivity
  have hlim : Tendsto (fun u : ℝ => 2 / (π * T) / u ^ 2) atBot (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ 2) atBot atTop :=
      (tendsto_pow_atTop (two_ne_zero)).comp tendsto_abs_atBot_atTop |>.congr fun u => by simp
    exact tendsto_const_nhds.div_atTop this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun u => fejer_nonneg hT u
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
    exact fejer_le_inv_sq hT hu.ne

theorem fejer_neg (T u : ℝ) : fejer T (-u) = fejer T u := by
  unfold fejer
  have : (fun t : ℝ => tri T t * Real.cos (t * -u)) = fun t => tri T t * Real.cos (t * u) := by
    funext t; rw [mul_neg, Real.cos_neg]
  rw [this]

/-- Fourier inversion for the Fejér pair: the transform of the kernel is the triangle. -/
theorem fejer_inv {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    ∫ u, (fejer T u : ℂ) * cexp (I * γ * u) = tri T γ := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  set f : ℝ → ℂ := fun t => (tri T t : ℂ) with hf
  have hfc : Continuous f := continuous_ofReal.comp (tri_continuous T)
  have hfi : Integrable f := (tri_integrable hT).ofReal
  -- the Fourier transform of `f`
  have hF : ∀ w : ℝ, 𝓕 f w = ((2 * π * fejer T (2 * π * w) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul,
      show fejer T (2 * π * w) = fejer T (-(2 * π * w)) from (fejer_neg T _).symm,
      ← integral_tri_cexp hT (-(2 * π * w))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show cexp (↑(-2 * π * t * w) * I) • f t =
      (tri T t : ℂ) * cexp (I * t * ((-(2 * π * w) : ℝ) : ℂ))
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hFi : Integrable (𝓕 f) := by
    have h1 : Integrable fun w : ℝ => fejer T (2 * π * w) :=
      (fejer_integrable hT).comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)
    have h2 : Integrable fun w : ℝ => ((2 * π * fejer T (2 * π * w) : ℝ) : ℂ) :=
      (h1.const_mul (2 * π)).ofReal
    exact h2.congr (Eventually.of_forall fun w => (hF w).symm)
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) γ
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  -- change variables `u = 2 π w`
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => (fejer T u : ℂ) * cexp (I * γ * u)) (2 * π)
  have hpos : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos)] at hsub
  have key : ∀ v : ℝ, cexp (↑(-2 * π * v * -γ) * I) • 𝓕 f v =
      ((2 * π : ℝ) : ℂ) * ((fejer T (2 * π * v) : ℂ) * cexp (I * γ * ((2 * π * v : ℝ) : ℂ))) := by
    intro v
    rw [hF v, smul_eq_mul]
    have h1 : (↑(-2 * π * v * -γ) : ℂ) * I = I * γ * ((2 * π * v : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]
    push_cast
    ring
  have hint : (∫ v : ℝ, cexp (↑(-2 * π * v * -γ) * I) • 𝓕 f v) =
      ((2 * π : ℝ) : ℂ) *
        ∫ v : ℝ, (fejer T (2 * π * v) : ℂ) * cexp (I * γ * ((2 * π * v : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall key)
  rw [hint, hsub] at hinv
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_mul] at hinv
  exact hinv

/-- The Fejér pair is a `BandKernel`. -/
theorem fejer_bandKernel {T : ℝ} (hT : 0 < T) : BandKernel T (tri T) (fejer T) where
  T_pos := hT
  k_cont := tri_continuous T
  k_supp := tri_supp hT
  K_nonneg := fejer_nonneg hT
  K_cont := fejer_continuous hT
  K_int := fejer_integrable hT
  K_atBot := fejer_tendsto_atBot hT
  K_eq := by
    intro u
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h := integral_tri_cexp hT u
    have hres : ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (I * t * u) =
        ∫ t, (tri T t : ℂ) * cexp (I * t * u) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have : tri T t = 0 := by
        apply tri_supp hT
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [this]; simp
    rw [hres, h]
    push_cast
    field_simp
  K_inv := fejer_inv hT

end MertensDisproof
