module

public import MertensDisproof.MertensDisproofKernel
public import MertensDisproof.MertensDisproofRecurrence
public import MertensDisproof.MertensDisproofPoles

@[expose] public section

/-!
# Ingham's argument with a band-limited kernel

If `a ≥ 0` eventually and its Laplace transform is `c / w - σ / (s ζ(s))` (`s = 1/2 + w`), then
for every real `y` the finite exponential sum over the zeros up to height `T`, weighted by the
kernel, is at most `c`.  This is the analytic half of the Odlyzko–te Riele disproof of the Mertens
conjecture.
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-- One-sided Laplace transform. -/
noncomputable def lap (a : ℝ → ℂ) (w : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), a u * cexp (-(w * u))

theorem lap_exp (γ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    lap (fun u : ℝ => cexp (I * γ * u)) w = 1 / (w - I * γ) := by
  have ha : (I * γ - w).re < 0 := by simpa using hw
  have h := integral_exp_mul_complex_Ioi ha 0
  have e : ∀ u : ℝ, cexp (I * γ * u) * cexp (-(w * u)) = cexp ((I * γ - w) * u) := by
    intro u; rw [← Complex.exp_add]; congr 1; ring
  unfold lap
  simp only [e]
  rw [h, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_sub w, neg_div_neg_eq]

theorem norm_cexp_I_mul_mul (t u : ℝ) : ‖cexp (I * t * u)‖ = 1 := by
  have : I * (t : ℂ) * (u : ℂ) = I * ((t * u : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cexp_I_mul_real]

theorem BandKernel.K_le {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) : ∃ B : ℝ, ∀ u, K u ≤ B := by
  refine ⟨(1 / (2 * Real.pi)) * ∫ t in Icc (-T) T, |k t|, fun u => ?_⟩
  have h1 : K u = ‖(K u : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hK.K_nonneg u)]
  have h2 : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, hK.K_eq u, norm_mul, h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ‖(k t : ℂ) * cexp (I * t * u)‖ = |k t|
  rw [norm_mul, norm_cexp_I_mul_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Fubini: the kernel-weighted integral of `a` is the `k`-weighted integral of its Laplace
transform along a vertical segment. -/
theorem fubini_kernel {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℂ} {ε : ℝ}
    (hint : IntegrableOn (fun u : ℝ => a u * (Real.exp (-(ε * u)) : ℂ)) (Ioi 0)) (y0 : ℝ) :
    ∫ u in Ioi (0 : ℝ), a u * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ) =
      (1 / (2 * Real.pi)) *
        ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * lap a (ε - I * t) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  set b : ℝ → ℂ := fun u => a u * (Real.exp (-(ε * u)) : ℂ) with hb
  set f : ℝ → ℝ → ℂ := fun t u => cexp (I * t * ((u - y0 : ℝ) : ℂ)) * ((k t : ℂ) * b u) with hf
  have h1 : ∀ t : ℝ, (k t : ℂ) * cexp (-(I * t * y0)) * lap a (ε - I * t) =
      ∫ u in Ioi (0 : ℝ), f t u := by
    intro t
    unfold lap
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e : cexp (-(I * t * y0)) * cexp (-((ε - I * t) * u)) =
        cexp (I * t * ((u - y0 : ℝ) : ℂ)) * cexp ((-(ε * u) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hf, hb, Complex.ofReal_exp]
    linear_combination ((k t : ℂ) * a u) * e
  have h2 : ∀ u : ℝ, ∫ t in Icc (-T) T, f t u = b u * (2 * Real.pi * (K (u - y0) : ℂ)) := by
    intro u
    have hk := hK.K_eq (u - y0)
    have e : ∀ t : ℝ, f t u = b u * ((k t : ℂ) * cexp (I * t * ((u - y0 : ℝ) : ℂ))) := by
      intro t; simp only [hf]; ring
    simp only [e]
    rw [integral_const_mul, hk, ← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel h2pi, one_mul]
  have hkint : Integrable (fun t : ℝ => (k t : ℂ)) (volume.restrict (Icc (-T) T)) :=
    (Complex.continuous_ofReal.comp hK.k_cont).integrableOn_Icc
  have hprod : Integrable (fun z : ℝ × ℝ => (k z.1 : ℂ) * b z.2)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hkint.mul_prod hint
  have hfint : Integrable (Function.uncurry f)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hc : Continuous fun z : ℝ × ℝ => cexp (I * z.1 * ((z.2 - y0 : ℝ) : ℂ)) := by fun_prop
    have := hprod.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun z => le_of_eq (norm_cexp_I_mul_mul z.1 (z.2 - y0)))
    exact this
  calc ∫ u in Ioi (0 : ℝ), b u * (K (u - y0) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ u in Ioi (0 : ℝ), b u * (2 * Real.pi * (K (u - y0) : ℂ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        show b u * (K (u - y0) : ℂ) = 1 / (2 * Real.pi) * (b u * (2 * Real.pi * (K (u - y0) : ℂ)))
        field_simp
    _ = (1 / (2 * Real.pi)) * ∫ u in Ioi (0 : ℝ), ∫ t in Icc (-T) T, f t u := by
        simp only [h2]
    _ = (1 / (2 * Real.pi)) * ∫ t in Icc (-T) T, ∫ u in Ioi (0 : ℝ), f t u := by
        rw [integral_integral_swap hfint]
    _ = _ := by simp only [h1]

/-- The tail of the kernel to the left of `-y0`. -/
noncomputable def tailK (K : ℝ → ℝ) (y0 : ℝ) : ℝ := ∫ v in Iic (-y0), K v

theorem tailK_eq (K : ℝ → ℝ) (y0 : ℝ) : ∫ u in Iic (0 : ℝ), K (u - y0) = tailK K y0 := by
  unfold tailK
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_sub_right_eq_self (fun v => (Iic (-y0)).indicator K v) y0]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show (Iic (0 : ℝ)).indicator (fun u => K (u - y0)) u = (Iic (-y0)).indicator K (u - y0)
  by_cases hu : u ≤ 0
  · rw [indicator_of_mem (mem_Iic.mpr hu), indicator_of_mem (mem_Iic.mpr (by linarith))]
  · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem]
    simp only [mem_Iic, not_le]; linarith [not_le.mp hu]

theorem tailK_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) :
    Tendsto (tailK K) atTop (𝓝 0) := by
  have h : tailK K = fun y0 => ∫ v, (Iic (-y0)).indicator K v := funext fun y0 =>
    (integral_indicator measurableSet_Iic).symm
  rw [h]
  have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (l := atTop) (F := fun y0 v => (Iic (-y0)).indicator K v) (f := fun _ => (0 : ℝ)) K
    (Eventually.of_forall fun y0 =>
      (hK.K_cont.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun y0 => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun x _ => hK.K_nonneg x) v)]
      exact indicator_le_self' (fun x _ => hK.K_nonneg x) v)
    hK.K_int
    (Eventually.of_forall fun v => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (-v)] with y0 hy0
      rw [indicator_of_notMem]
      simp only [mem_Iic, not_le]; linarith)
  simpa using this

/-- Limit `ε → 0` of the kernel-weighted integral of a damped exponential. -/
theorem exp_kernel_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u in Ioi (0 : ℝ),
        cexp (I * γ * u) * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), cexp (I * γ * u) * (K (u - y0) : ℂ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => K (u - y0)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
    have := hK.K_cont
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hε' : (0 : ℝ) < ε := hε
    have hu' : (0 : ℝ) < u := hu
    rw [norm_mul, norm_mul, norm_cexp_I_mul_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hK.K_nonneg _), one_mul]
    have : Real.exp (-(ε * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_left (hK.K_nonneg _) this
  · exact (hK.K_int.comp_sub_right y0).integrableOn
  · refine Eventually.of_forall fun u => ?_
    have hc : Continuous fun ε : ℝ =>
        cexp (I * γ * u) * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this

/-- The undamped exponential integral is the kernel value up to the tail. -/
theorem exp_kernel_limit {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    ‖(∫ u in Ioi (0 : ℝ), cexp (I * γ * u) * (K (u - y0) : ℂ)) - cexp (I * γ * y0) * k γ‖
      ≤ tailK K y0 := by
  set g : ℝ → ℂ := fun u => cexp (I * γ * u) * (K (u - y0) : ℂ) with hg
  have hgn : ∀ u, ‖g u‖ = K (u - y0) := by
    intro u
    rw [hg, norm_mul, norm_cexp_I_mul_mul, Complex.norm_real,
      Real.norm_of_nonneg (hK.K_nonneg _), one_mul]
  have hgint : Integrable g := by
    have h1 : Integrable (fun u : ℝ => ((K (u - y0) : ℝ) : ℂ)) :=
      (hK.K_int.comp_sub_right y0).ofReal
    have hc : Continuous fun u : ℝ => cexp (I * γ * u) := by fun_prop
    exact h1.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun u => le_of_eq (norm_cexp_I_mul_mul γ u))
  have htot : ∫ u, g u = cexp (I * γ * y0) * k γ := by
    have hsh := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ => (K v : ℂ) * cexp (I * γ * v)) y0
    rw [hK.K_inv γ] at hsh
    rw [← hsh, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show cexp (I * γ * u) * (K (u - y0) : ℂ) =
      cexp (I * γ * y0) * ((K (u - y0) : ℂ) * cexp (I * γ * ((u - y0 : ℝ) : ℂ)))
    have e : cexp (I * γ * u) = cexp (I * γ * y0) * cexp (I * γ * ((u - y0 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := (0 : ℝ)))
    hgint
  rw [compl_Iic, htot] at hsplit
  have : (∫ u in Ioi (0 : ℝ), g u) - cexp (I * γ * y0) * k γ = -∫ u in Iic (0 : ℝ), g u := by
    rw [← hsplit]; ring
  rw [this, norm_neg, ← tailK_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [hgn]

/-! ### Lower bound from eventual nonnegativity -/

/-- Contribution of the initial segment, where `a` may be negative. -/
noncomputable def E0 (a K : ℝ → ℝ) (u0 y0 : ℝ) : ℝ := ∫ u in Ioc 0 u0, |a u| * K (u - y0)

theorem abs_integrableOn_Ioc {a : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (u0 : ℝ) :
    IntegrableOn (fun u => |a u|) (Ioc 0 u0) := by
  have h1 : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioc 0 u0) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hc : Continuous fun u : ℝ => Real.exp (ε * u) := by fun_prop
  have h2 : IntegrableOn (fun u => a u * Real.exp (-(ε * u)) * Real.exp (ε * u)) (Ioc 0 u0) := by
    refine Integrable.mul_bdd (c := Real.exp (ε * u0)) h1 hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hε)
  have h3 : (fun u => a u * Real.exp (-(ε * u)) * Real.exp (ε * u)) = a := by
    funext u; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h3] at h2
  exact h2.abs

theorem kernel_lower_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℝ} {u0 : ℝ}
    (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (y0 : ℝ) :
    -E0 a K u0 y0 ≤ ∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hKc : Continuous fun u : ℝ => K (u - y0) := hK.K_cont.comp (continuous_id.sub continuous_const)
  have hKb : ∀ u : ℝ, ‖K (u - y0)‖ ≤ B := fun u => by
    rw [Real.norm_of_nonneg (hK.K_nonneg _)]; exact hB _
  have hi1 : IntegrableOn (fun u => a u * Real.exp (-(ε * u)) * K (u - y0)) (Ioi 0) :=
    Integrable.mul_bdd (c := B) hint hKc.aestronglyMeasurable (Eventually.of_forall hKb)
  have hi2 : IntegrableOn (fun u => |a u| * K (u - y0)) (Ioc 0 u0) :=
    Integrable.mul_bdd (c := B) (abs_integrableOn_Ioc hε.le hint u0) hKc.aestronglyMeasurable
      (Eventually.of_forall hKb)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi (le_refl u0)) measurableSet_Ioi
    (hi1.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioi_subset_Ioi hu0))
  rw [Ioc_union_Ioi_eq_Ioi hu0] at hsplit
  rw [hsplit]
  have hA : -E0 a K u0 y0 ≤ ∫ u in Ioc 0 u0, a u * Real.exp (-(ε * u)) * K (u - y0) := by
    unfold E0
    rw [← integral_neg]
    refine setIntegral_mono_on hi2.neg (hi1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu => ?_
    have he1 : Real.exp (-(ε * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    have he0 : 0 < Real.exp (-(ε * u)) := Real.exp_pos _
    have h1 : -|a u| ≤ a u * Real.exp (-(ε * u)) := by
      nlinarith [neg_abs_le (a u), abs_nonneg (a u),
        mul_nonneg (by linarith [neg_abs_le (a u)] : 0 ≤ a u + |a u|) he0.le,
        mul_nonneg (abs_nonneg (a u)) (by linarith : 0 ≤ 1 - Real.exp (-(ε * u)))]
    have := mul_le_mul_of_nonneg_right h1 (hK.K_nonneg (u - y0))
    simpa [neg_mul] using this
  have hBn : 0 ≤ ∫ u in Ioi u0, a u * Real.exp (-(ε * u)) * K (u - y0) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (mul_nonneg (hpos u (le_of_lt hu)) (Real.exp_pos _).le) (hK.K_nonneg _)
  linarith

theorem E0_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (u0 : ℝ) :
    Tendsto (E0 a K u0) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hab := abs_integrableOn_Ioc hε hint u0
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 u0))
    (l := atTop) (F := fun y0 u => |a u| * K (u - y0)) (f := fun _ => (0 : ℝ))
    (fun u => |a u| * B)
    (Eventually.of_forall fun y0 => hab.aestronglyMeasurable.mul
      (hK.K_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y0 => Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK.K_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))
    (hab.mul_const B)
    (Eventually.of_forall fun u => by
      have hsub : Tendsto (fun y0 : ℝ => u - y0) atTop atBot :=
        tendsto_atBot.mpr fun b => (eventually_ge_atTop (u - b)).mono fun y0 h => by linarith
      have hK0 : Tendsto (fun y0 : ℝ => K (u - y0)) atTop (𝓝 0) := hK.K_atBot.comp hsub
      simpa using hK0.const_mul |a u|)
  have h0 : (∫ _u in Ioc 0 u0, (0 : ℝ)) = 0 := integral_zero _ _
  rw [h0] at this
  exact this

/-! ### The pole-subtracted part -/

theorem line_re (ε t : ℝ) : ((1 / 2 : ℂ) + ε - I * t).re = 1 / 2 + ε := by simp

theorem line_im (ε t : ℝ) : ((1 / 2 : ℂ) + ε - I * t).im = -t := by simp

theorem norm_cexp_neg_I_mul_mul (t u : ℝ) : ‖cexp (-(I * t * u))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem measurable_Phi (Q : Finset ℝ) : Measurable (Phi Q) := by
  have hζ : Measurable riemannZeta := measurable_of_continuousOn_compl_singleton 1
    (fun z hz => (differentiableAt_riemannZeta hz).continuousAt.continuousWithinAt)
  have h1 : Measurable fun s : ℂ => (s * riemannZeta s)⁻¹ := (measurable_id.mul hζ).inv
  have h2 : Measurable fun s : ℂ => ∑ γ ∈ Q, res γ * (s - rho γ)⁻¹ :=
    Finset.measurable_fun_sum Q fun γ _ => (measurable_id.sub measurable_const).inv.const_mul _
  have h3 := h1.sub h2
  have e : Phi Q = (fun s : ℂ => (s * riemannZeta s)⁻¹) -
      fun s => ∑ γ ∈ Q, res γ * (s - rho γ)⁻¹ := by
    funext s; simp only [Phi, polePart, Pi.sub_apply, div_eq_mul_inv, one_mul]
  rw [e]; exact h3

theorem Phi_segment_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (y0 : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t in Icc (-T) T,
        (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)) (𝓝[>] 0)
      (𝓝 (∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t))) := by
  obtain ⟨C, hC⟩ := Phi_bounded hQ hRH
  have hΦ := measurable_Phi Q
  have hkm : Measurable fun t : ℝ => (k t : ℂ) * cexp (-(I * t * y0)) := by
    have := hK.k_cont
    exact Continuous.measurable (by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |k t| * C) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    have hl : Measurable fun t : ℝ => (1 / 2 : ℂ) + ε - I * t := Continuous.measurable (by fun_prop)
    exact hkm.mul (hΦ.comp hl)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε hε4
    have hε' : (0 : ℝ) < ε := hε
    have hε4' : ε ≤ 1 / 4 := hε4
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have hb := hC (1 / 2 + ε - I * t) (by rw [line_re]; linarith) (by rw [line_re]; linarith)
      (by rw [line_im, abs_neg]; exact abs_le.mpr ht)
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · exact (hK.k_cont.abs.mul continuous_const).integrableOn_Icc
  · have hnull : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (↑(Q.image fun x : ℝ => -x) : Set ℝ) :=
      (Finset.countable_toSet _).ae_notMem volume
    refine (ae_restrict_iff' measurableSet_Icc).mpr (hnull.mono fun t ht htI => ?_)
    have htQ : -t ∉ Q := fun h => ht (by
      rw [Finset.mem_coe, Finset.mem_image]; exact ⟨-t, h, neg_neg t⟩)
    exact (Phi_tendsto hQ (abs_le.mpr htI) htQ).const_mul _

theorem Phi_segment_RL {T : ℝ} (k : ℝ → ℝ) (Q : Finset ℝ) :
    Tendsto (fun y0 : ℝ => ∫ t in Icc (-T) T,
        (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t)) atTop (𝓝 0) := by
  set f : ℝ → ℂ := (Icc (-T) T).indicator (fun t => (k t : ℂ) * Phi Q (1 / 2 - I * t)) with hf
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have hdiv : Tendsto (fun y0 : ℝ => y0 / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine (hRL.comp hdiv).congr fun y0 => ?_
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, hf]
  by_cases hv : v ∈ Icc (-T) T
  · rw [indicator_of_mem hv, indicator_of_mem hv]
    have e : ((2 * Real.pi * -(v * (y0 / (2 * Real.pi))) : ℝ) : ℂ) * I = -(I * v * y0) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp
    rw [e, smul_eq_mul]; ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]

end MertensDisproof
