module

public import MertensDisproof.MertensDisproofMoebius

@[expose] public section

/-!
# Landau's theorem for a Laplace transform with a nonnegative integrand

For a measurable `g ≥ 0` on `(0, ∞)`, the Laplace transform `∫ g(u) e^{-wu} du` cannot be continued
analytically across the real point of its abscissa of convergence.  We prove the form needed
here: if the transform converges for `Re w > ε₁` and agrees near a real point `p > ε₁` with a
function holomorphic on a disc about `p` that reaches the real point `b < p`, then the transform
converges at `b` as well (`landau_step`); iterating gives convergence on the whole half-plane on
which a continuation exists along the real axis (`landau`).
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-- `u^n e^{-δu} ≤ n!/δ^n` for `u ≥ 0`. -/
theorem pow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n * Real.exp (-(δ * u)) ≤ n.factorial / δ ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := δ * u) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hδn : 0 < δ ^ n := pow_pos hδ n
  rw [div_le_iff₀ hf] at h
  rw [le_div_iff₀ hδn, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  calc u ^ n * δ ^ n = (δ * u) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp (δ * u) * n.factorial := h
    _ = n.factorial * Real.exp (δ * u) := mul_comm _ _

/-- The `n`-th derivative of the Laplace transform of a real function. -/
noncomputable def lapn (g : ℝ → ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))

theorem lapn_zero (g : ℝ → ℝ) (w : ℂ) : lapn g 0 w = lap (fun u => (g u : ℂ)) w := by
  simp [lapn, lap]

theorem norm_lapn_integrand_le {g : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (n : ℕ) {z : ℂ}
    (hz : ε + δ ≤ z.re) {u : ℝ} (hu : 0 < u) :
    ‖(g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(z * u))‖ ≤
      n.factorial / δ ^ n * |g u * Real.exp (-(ε * u))| := by
  have hre : (-(z * (u : ℂ))).re = -(z.re * u) := by simp
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
    Complex.norm_exp, hre, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 := pow_mul_exp_neg_le hδ n hu.le
  have h2 : Real.exp (-(z.re * u)) ≤ Real.exp (-(ε * u)) * Real.exp (-(δ * u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc |g u| * u ^ n * Real.exp (-(z.re * u))
      ≤ |g u| * u ^ n * (Real.exp (-(ε * u)) * Real.exp (-(δ * u))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (u ^ n * Real.exp (-(δ * u))) * (|g u| * Real.exp (-(ε * u))) := by ring
    _ ≤ n.factorial / δ ^ n * (|g u| * Real.exp (-(ε * u))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

theorem lapn_integrand_measurable {g : ℝ → ℝ} (hg : Measurable g) (n : ℕ) (w : ℂ) :
    Measurable fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u)) := by
  have h1 : Measurable fun u : ℝ => (g u : ℂ) := Complex.measurable_ofReal.comp hg
  have h2 : Continuous fun u : ℝ => (-(u : ℂ)) ^ n * cexp (-(w * u)) := by fun_prop
  have e : (fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))) =
      (fun u : ℝ => (g u : ℂ)) * fun u : ℝ => (-(u : ℂ)) ^ n * cexp (-(w * u)) := by
    funext u; simp [mul_assoc]
  rw [e]
  exact h1.mul h2.measurable

theorem lapn_integrable {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ)
    {w : ℂ} (hw : ε₁ < w.re) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))) (Ioi 0) := by
  obtain ⟨ε, h1, h2⟩ := exists_between hw
  have hb := ((hint ε h1).abs.const_mul ((n.factorial : ℝ) / (w.re - ε) ^ n))
  refine Integrable.mono' hb (lapn_integrand_measurable hg n w).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  exact norm_lapn_integrand_le (sub_pos.mpr h2) n (by linarith) hu

theorem lapn_hasDerivAt {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ)
    {w : ℂ} (hw : ε₁ < w.re) : HasDerivAt (lapn g n) (lapn g (n + 1) w) w := by
  set δ : ℝ := (w.re - ε₁) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hball : ∀ z ∈ Metric.ball w δ, ε₁ + δ + δ ≤ z.re := by
    intro z hz
    have h1 : |z.re - w.re| < δ := by
      have := (Complex.abs_re_le_norm (z - w)).trans_lt (by simpa [dist_eq_norm] using hz)
      simpa using this
    have := (abs_lt.mp h1).1
    rw [hδdef] at this ⊢
    linarith
  have hb := ((hint (ε₁ + δ) (by linarith)).abs.const_mul (((n + 1).factorial : ℝ) / δ ^ (n + 1)))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (u : ℝ) => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(z * u)))
    (F' := fun (z : ℂ) (u : ℝ) => (g u : ℂ) * (-(u : ℂ)) ^ (n + 1) * cexp (-(z * u)))
    (x₀ := w) (s := Metric.ball w δ)
    (bound := fun u => ((n + 1).factorial : ℝ) / δ ^ (n + 1) *
      |g u * Real.exp (-((ε₁ + δ) * u))|)
    (Metric.ball_mem_nhds w hδ)
    (Eventually.of_forall fun z => (lapn_integrand_measurable hg n z).aestronglyMeasurable)
    (lapn_integrable hg hint n hw)
    (lapn_integrand_measurable hg (n + 1) w).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu z hz =>
      norm_lapn_integrand_le hδ (n + 1) (hball z hz) hu))
    hb
    (Eventually.of_forall fun u z _ => by
      have h1 : HasDerivAt (fun z : ℂ => cexp (-(z * u))) (cexp (-(z * u)) * (-(u : ℂ))) z := by
        have h0 : HasDerivAt (fun z : ℂ => -(z * (u : ℂ))) (-(u : ℂ)) z := by
          have := ((hasDerivAt_id z).mul_const (u : ℂ)).neg
          rw [one_mul] at this
          exact this
        exact h0.cexp
      have h2 := h1.const_mul ((g u : ℂ) * (-(u : ℂ)) ^ n)
      have e : (g u : ℂ) * (-(u : ℂ)) ^ n * (cexp (-(z * u)) * (-(u : ℂ))) =
          (g u : ℂ) * (-(u : ℂ)) ^ (n + 1) * cexp (-(z * u)) := by ring
      rw [e] at h2
      exact h2)
  exact key.2

theorem iteratedDeriv_lapn {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ) :
    ∀ w : ℂ, ε₁ < w.re → iteratedDeriv n (lapn g 0) w = lapn g n w := by
  induction n with
  | zero => intro w _; rw [iteratedDeriv_zero]
  | succ n ih =>
    intro w hw
    have ho : IsOpen {z : ℂ | ε₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (lapn g 0) =ᶠ[𝓝 w] lapn g n := by
      filter_upwards [ho.mem_nhds hw] with z hz using ih z hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (lapn_hasDerivAt hg hint n hw).deriv

/-- Monotonicity of the convergence condition for a nonnegative integrand. -/
theorem integrableOn_exp_mono {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u)
    {b ε : ℝ} (hbε : b ≤ ε)
    (hb : IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0)) :
    IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
  have hm : Measurable fun u : ℝ => g u * Real.exp (-(ε * u)) :=
    hg.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-(ε * u))).measurable
  refine Integrable.mono' hb hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos u hu'), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hpos u hu')
  nlinarith

/-- **Landau's theorem, one step.** A Laplace transform with nonnegative integrand converges at
every real point reached by the Taylor expansion of an analytic continuation. -/
theorem landau_step {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0))
    {p ρ b : ℝ} (hp : ε₁ < p) (hb1 : b < p) (hb2 : p - b < ρ) {Ψ : ℂ → ℂ}
    (hΨ : DifferentiableOn ℂ Ψ (Metric.ball (p : ℂ) ρ)) (hev : Ψ =ᶠ[𝓝 (p : ℂ)] lapn g 0) :
    IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0) := by
  have hpre : ε₁ < ((p : ℝ) : ℂ).re := by simpa using hp
  have hbmem : (b : ℂ) ∈ Metric.ball (p : ℂ) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hb1)]
    exact hb2
  have hT := Complex.hasSum_taylorSeries_on_ball hΨ hbmem
  -- the real terms of the series
  set h : ℕ → ℝ → ℝ := fun n u =>
    g u * Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) with hh
  have hfun : ∀ n u, ((h n u : ℝ) : ℂ) = ((n.factorial : ℂ))⁻¹ * (((b : ℂ) - p) ^ n *
      ((g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-((p : ℂ) * u)))) := by
    intro n u
    have e : (((p : ℂ) - b) * u) ^ n = ((b : ℂ) - p) ^ n * (-(u : ℂ)) ^ n := by
      rw [← mul_pow]; congr 1; ring
    simp only [hh]
    push_cast
    rw [e]
    ring
  have hci : ∀ n, IntegrableOn (fun u : ℝ => ((h n u : ℝ) : ℂ)) (Ioi 0) := by
    intro n
    have := ((lapn_integrable hg hint n hpre).const_mul (((b : ℂ) - p) ^ n)).const_mul
      ((n.factorial : ℂ))⁻¹
    exact this.congr (Eventually.of_forall fun u => (hfun n u).symm)
  have hri : ∀ n, IntegrableOn (h n) (Ioi 0) := by
    intro n
    have := (hci n).re
    simpa using this
  have hnn : ∀ n u, 0 < u → 0 ≤ h n u := by
    intro n u hu
    have := hpos u hu
    have hpb : 0 ≤ (p - b) * u := mul_nonneg (sub_pos.mpr hb1).le hu.le
    simp only [hh]
    positivity
  set t : ℕ → ℝ := fun n => ∫ u in Ioi (0 : ℝ), h n u with ht
  have htn : ∀ n, 0 ≤ t n := fun n =>
    setIntegral_nonneg measurableSet_Ioi fun u hu => hnn n u hu
  have hterm : ∀ n, ((n.factorial : ℂ))⁻¹ • ((b : ℂ) - p) ^ n • iteratedDeriv n Ψ (p : ℂ) =
      ((t n : ℝ) : ℂ) := by
    intro n
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_lapn hg hint n _ hpre, smul_eq_mul, smul_eq_mul,
      lapn, ← integral_const_mul, ← integral_const_mul, ht]
    simp only
    rw [show ((∫ u in Ioi (0 : ℝ), h n u : ℝ) : ℂ) = ∫ u in Ioi (0 : ℝ), ((h n u : ℝ) : ℂ) from
      integral_ofReal.symm]
    exact integral_congr_ae (Eventually.of_forall fun u => (hfun n u).symm)
  have hsum : Summable t := by
    have h1 : Summable fun n => ((t n : ℝ) : ℂ) := by
      have := hT.summable
      simpa only [hterm] using this
    exact Complex.summable_ofReal.mp h1
  -- exchange sum and integral
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b * u))) =
      ∑' n, ENNReal.ofReal (h n u) := by
    intro u hu
    have hs : HasSum (fun n : ℕ => ((p - b) * u) ^ n / n.factorial) (Real.exp ((p - b) * u)) := by
      have := NormedSpace.expSeries_div_hasSum_exp ((p - b) * u)
      rwa [← Real.exp_eq_exp_ℝ] at this
    have hs2 := hs.mul_left (g u * Real.exp (-(p * u)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n u hu) hs2.summable, hs2.tsum_eq,
      mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hmeas : ∀ n, Measurable (h n) := by
    intro n
    have hc : Continuous fun u : ℝ => Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) := by
      fun_prop
    have e : h n = g * fun u : ℝ =>
        Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) := by
      funext u; simp [hh, mul_assoc]
    rw [e]
    exact hg.mul hc.measurable
  have key : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b * u))) =
      ENNReal.ofReal (∑' n, t n) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum fun n => (hmeas n).ennreal_ofReal.aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg htn hsum]
    refine tsum_congr fun n => ?_
    rw [ht]
    exact (ofReal_integral_eq_lintegral_ofReal (hri n)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hnn n u hu))).symm
  have hm : Measurable fun u : ℝ => g u * Real.exp (-(b * u)) :=
    hg.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-(b * u))).measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u hu => mul_nonneg (hpos u (mem_Ioi.mp hu)) (Real.exp_pos _).le)), key]
  exact ENNReal.ofReal_lt_top

/-- **Landau's theorem.** If the transform of a nonnegative `g` converges somewhere and every
half-line of convergence `(ε₁, ∞)` with `ε₁ > 0` can be extended to the left, then the transform
converges for every `ε > 0`. -/
theorem landau {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (h0 : ∀ ε, ε₀ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0))
    (hstep : ∀ ε₁, 0 < ε₁ →
      (∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) →
      ∃ b, b < ε₁ ∧ IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0)) :
    ∀ ε, 0 < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
  set S : Set ℝ := {e | 0 ≤ e ∧
    ∀ ε, e < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)} with hS
  have hne : S.Nonempty := ⟨ε₀, hε₀, h0⟩
  have hbdd : BddBelow S := ⟨0, fun e he => he.1⟩
  have hm0 : 0 ≤ sInf S := le_csInf hne fun e he => he.1
  have hall : ∀ ε, sInf S < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    obtain ⟨e, he, heε⟩ := exists_lt_of_csInf_lt hne hε
    exact he.2 ε heε
  rcases hm0.lt_or_eq with hpos' | hz
  · obtain ⟨b, hb, hbi⟩ := hstep (sInf S) hpos' hall
    have hmem : max b 0 ∈ S :=
      ⟨le_max_right _ _, fun ε hε =>
        integrableOn_exp_mono hg hpos ((le_max_left b 0).trans hε.le) hbi⟩
    have := csInf_le hbdd hmem
    have : max b 0 < sInf S := max_lt hb hpos'
    linarith
  · intro ε hε
    exact hall ε (by rw [← hz]; exact hε)

end MertensDisproof
