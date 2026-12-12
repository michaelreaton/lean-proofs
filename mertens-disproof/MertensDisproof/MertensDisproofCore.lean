module

public import MertensDisproof.MertensDisproofIngham

@[expose] public section

/-!
# The core inequality

`ingham_core`: if `a ≥ 0` eventually and the Laplace transform of `a` is
`c / w - σ / (s ζ(s))`, `s = 1/2 + w`, then for every real `y`

  `σ * Re (∑_{γ ∈ Q} k(γ) res(γ) e^{iγy}) ≤ c * k(0)`,

where `Q` is the complete list of ordinates of zeros `1/2 + iγ`, `|γ| ≤ T` (all simple), and
`k` is the Fourier transform of a nonnegative integrable kernel, supported in `[-T, T]`.
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-- `e^{iγu}`. -/
noncomputable abbrev eexp (γ u : ℝ) : ℂ := cexp (I * γ * u)

/-- `e^{-εu}` as a complex number. -/
noncomputable abbrev damp (ε u : ℝ) : ℂ := (Real.exp (-(ε * u)) : ℂ)

theorem lap_eexp (γ : ℝ) {w : ℂ} (hw : 0 < w.re) : lap (eexp γ) w = 1 / (w - I * γ) :=
  lap_exp γ hw

theorem norm_eexp (γ u : ℝ) : ‖eexp γ u‖ = 1 := norm_cexp_I_mul_mul γ u

theorem eexp_zero (u : ℝ) : eexp 0 u = 1 := by simp [eexp]

theorem norm_one_div_two_pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
  have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The damped, kernel-weighted integral of `e^{iγu}`. -/
noncomputable def Pint (K : ℝ → ℝ) (γ ε y0 : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * (K (u - y0) : ℂ)

/-- Its limit as `ε → 0`. -/
noncomputable def Pint0 (K : ℝ → ℝ) (γ y0 : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), eexp γ u * (K (u - y0) : ℂ)

/-- The pole-subtracted part at distance `ε` from the critical line. -/
noncomputable def RPhiε (T : ℝ) (k : ℝ → ℝ) (Q : Finset ℝ) (ε y0 : ℝ) : ℂ :=
  ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)

/-- The pole-subtracted part on the critical line. -/
noncomputable def RPhi (T : ℝ) (k : ℝ → ℝ) (Q : Finset ℝ) (y0 : ℝ) : ℂ :=
  ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t)

/-- The exponential sum over the zeros. -/
noncomputable def Ssum (k : ℝ → ℝ) (Q : Finset ℝ) (y0 : ℝ) : ℂ :=
  ∑ γ ∈ Q, (k γ : ℂ) * (res γ * eexp γ y0)

/-- The total error at `y0`. -/
noncomputable def errB (a K k : ℝ → ℝ) (Q : Finset ℝ) (T u0 c σ y0 : ℝ) : ℝ :=
  E0 a K u0 y0 + (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖) * tailK K y0 +
    |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖

/-- `a - c + σ ∑ res(γ) e^{iγu}`: the function whose transform is the pole-subtracted part. -/
noncomputable def atot (a : ℝ → ℝ) (Q : Finset ℝ) (c σ : ℝ) (u : ℝ) : ℂ :=
  (a u : ℂ) - c * eexp 0 u + σ * ∑ γ ∈ Q, res γ * eexp γ u

theorem lin_integral {μ : Measure ℝ} (Q : Finset ℝ) {Fa : ℝ → ℂ} {F : ℝ → ℝ → ℂ} (c σ : ℂ)
    (r : ℝ → ℂ) (hFa : Integrable Fa μ) (hF : ∀ γ, Integrable (F γ) μ) :
    ∫ u, (Fa u - c * F 0 u + σ * ∑ γ ∈ Q, r γ * F γ u) ∂μ =
      (∫ u, Fa u ∂μ) - c * (∫ u, F 0 u ∂μ) + σ * ∑ γ ∈ Q, r γ * ∫ u, F γ u ∂μ := by
  have h1 : Integrable (fun u => c * F 0 u) μ := (hF 0).const_mul c
  have h2 : Integrable (fun u => ∑ γ ∈ Q, r γ * F γ u) μ :=
    integrable_finsetSum Q fun γ _ => (hF γ).const_mul (r γ)
  have e1 : ∫ u, (Fa u - c * F 0 u + σ * ∑ γ ∈ Q, r γ * F γ u) ∂μ =
      ∫ u, (Fa u - c * F 0 u) ∂μ + ∫ u, σ * ∑ γ ∈ Q, r γ * F γ u ∂μ :=
    integral_add (hFa.sub h1) (h2.const_mul σ)
  have e2 : ∫ u, (Fa u - c * F 0 u) ∂μ = ∫ u, Fa u ∂μ - ∫ u, c * F 0 u ∂μ := integral_sub hFa h1
  have e3 : ∫ u, ∑ γ ∈ Q, r γ * F γ u ∂μ = ∑ γ ∈ Q, ∫ u, r γ * F γ u ∂μ :=
    integral_finsetSum Q fun γ _ => (hF γ).const_mul (r γ)
  rw [e1, e2, integral_const_mul, integral_const_mul, e3]
  simp only [integral_const_mul]

theorem integrableOn_a_damp {a : ℝ → ℝ} {ε : ℝ}
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) :
    IntegrableOn (fun u => (a u : ℂ) * damp ε u) (Ioi 0) := by
  have h : Integrable (fun u => ((a u * Real.exp (-(ε * u)) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.ofReal hint
  refine h.congr (Eventually.of_forall fun u => ?_)
  show ((a u * Real.exp (-(ε * u)) : ℝ) : ℂ) = (a u : ℂ) * damp ε u
  push_cast; rfl

theorem integrableOn_eexp_damp {ε : ℝ} (hε : 0 < ε) (γ : ℝ) :
    IntegrableOn (fun u => eexp γ u * damp ε u) (Ioi 0) := by
  have hre : (I * γ - ε : ℂ).re < 0 := by simpa using hε
  refine (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun (fun u _ => ?_) measurableSet_Ioi
  show cexp ((I * γ - ε) * u) = eexp γ u * damp ε u
  simp only [eexp, damp, Complex.ofReal_exp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem weighted_lin {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) (c σ : ℝ)
    (W : ℝ → ℂ) (B : ℝ) (hWm : AEStronglyMeasurable W (volume.restrict (Ioi (0 : ℝ))))
    (hWb : ∀ u, ‖W u‖ ≤ B) :
    ∫ u in Ioi (0 : ℝ), atot a Q c σ u * damp ε u * W u =
      (∫ u in Ioi (0 : ℝ), (a u : ℂ) * damp ε u * W u) -
        c * (∫ u in Ioi (0 : ℝ), eexp 0 u * damp ε u * W u) +
        σ * ∑ γ ∈ Q, res γ * ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * W u := by
  have h1 : Integrable (fun u => (a u : ℂ) * damp ε u * W u) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.mul_bdd (c := B) (integrableOn_a_damp hint) hWm (Eventually.of_forall hWb)
  have h2 : ∀ γ : ℝ, Integrable (fun u => eexp γ u * damp ε u * W u)
      (volume.restrict (Ioi (0 : ℝ))) := fun γ =>
    Integrable.mul_bdd (c := B) (integrableOn_eexp_damp hε γ) hWm (Eventually.of_forall hWb)
  rw [← lin_integral Q (c : ℂ) (σ : ℂ) res h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show atot a Q c σ u * damp ε u * W u = (a u : ℂ) * damp ε u * W u -
    c * (eexp 0 u * damp ε u * W u) + σ * ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u * W u)
  have hs : (∑ γ ∈ Q, res γ * (eexp γ u * damp ε u * W u)) =
      (∑ γ ∈ Q, res γ * eexp γ u) * damp ε u * W u := by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hs, atot]; ring

theorem integrableOn_atot_damp {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) (c σ : ℝ) :
    IntegrableOn (fun u => atot a Q c σ u * damp ε u) (Ioi 0) := by
  have h1 := integrableOn_a_damp hint
  have h2 := integrableOn_eexp_damp hε
  have h3 : Integrable (fun u => ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_finsetSum Q fun γ _ => (h2 γ).const_mul (res γ)
  have h4 := (h1.sub ((h2 0).const_mul (c : ℂ))).add (h3.const_mul (σ : ℂ))
  refine h4.congr (Eventually.of_forall fun u => ?_)
  show (a u : ℂ) * damp ε u - c * (eexp 0 u * damp ε u) +
    σ * ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u) = atot a Q c σ u * damp ε u
  have hs : (∑ γ ∈ Q, res γ * (eexp γ u * damp ε u)) =
      (∑ γ ∈ Q, res γ * eexp γ u) * damp ε u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hs, atot]; ring

theorem lap_eq_weighted (b : ℝ → ℂ) (ε t : ℝ) :
    lap b (ε - I * t) = ∫ u in Ioi (0 : ℝ), b u * damp ε u * cexp (I * t * u) := by
  unfold lap
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show b u * cexp (-((ε - I * t) * u)) = b u * damp ε u * cexp (I * t * u)
  simp only [damp, Complex.ofReal_exp]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem lap_atot {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) {c σ : ℝ}
    {t : ℝ}
    (hG : lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
      σ / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) :
    lap (atot a Q c σ) (ε - I * t) = -(σ * Phi Q (1 / 2 + ε - I * t)) := by
  have hw : 0 < ((ε : ℂ) - I * t).re := by simpa using hε
  have hc : Continuous fun u : ℝ => cexp (I * t * u) := by fun_prop
  have hlin := weighted_lin hε hint Q c σ (fun u : ℝ => cexp (I * t * u)) 1
    hc.aestronglyMeasurable (fun u => (norm_cexp_I_mul_mul t u).le)
  have hsum : (∑ γ ∈ Q, res γ * ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * cexp (I * t * u)) =
      polePart Q (1 / 2 + ε - I * t) := by
    unfold polePart
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hs : (1 / 2 + ε - I * t : ℂ) - rho γ = ε - I * t - I * γ := by
      simp only [rho]; ring
    rw [← lap_eq_weighted (eexp γ) ε t, lap_eexp γ hw, hs, mul_one_div]
  rw [lap_eq_weighted, hlin, ← lap_eq_weighted (fun u => (a u : ℂ)) ε t,
    ← lap_eq_weighted (eexp 0) ε t, hsum, hG, lap_eexp 0 hw, Phi]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  ring

/-- The identity behind the method, at distance `ε` from the critical line. -/
theorem kernel_identity {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) {c σ : ℝ}
    (hG : ∀ t : ℝ, |t| ≤ T → lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
      σ / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y0 : ℝ) :
    ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) =
      c * Pint K 0 ε y0 - σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 -
        σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hKc : Continuous fun u : ℝ => ((K (u - y0) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hK.K_cont.comp (continuous_id.sub continuous_const))
  have hlin := weighted_lin hε hint Q c σ (fun u : ℝ => ((K (u - y0) : ℝ) : ℂ)) B
    hKc.aestronglyMeasurable (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hK.K_nonneg _)]; exact hB _)
  have hfub := fubini_kernel hK (integrableOn_atot_damp hε hint Q c σ) y0
  have hrhs : ∫ t in Icc (-T) T,
      (k t : ℂ) * cexp (-(I * t * y0)) * lap (atot a Q c σ) (ε - I * t) =
      -(σ * RPhiε T k Q ε y0) := by
    unfold RPhiε
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show (k t : ℂ) * cexp (-(I * t * y0)) * lap (atot a Q c σ) (ε - I * t) =
      -(σ * ((k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)))
    rw [lap_atot hε hint Q (hG t (abs_le.mpr ht))]; ring
  have hla : ∫ u in Ioi (0 : ℝ), (a u : ℂ) * damp ε u * ((K (u - y0) : ℝ) : ℂ) =
      ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show (a u : ℂ) * damp ε u * ((K (u - y0) : ℝ) : ℂ) =
      ((a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ)
    push_cast; rfl
  have hcomb : ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) -
      c * Pint K 0 ε y0 + σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 =
      (1 / (2 * Real.pi)) * -(σ * RPhiε T k Q ε y0) := by
    rw [← hla, ← hrhs, ← hfub]
    exact hlin.symm
  linear_combination hcomb

theorem Pint_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    Tendsto (fun ε : ℝ => Pint K γ ε y0) (𝓝[>] 0) (𝓝 (Pint0 K γ y0)) :=
  exp_kernel_tendsto hK γ y0

theorem Pint0_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    ‖Pint0 K γ y0 - eexp γ y0 * k γ‖ ≤ tailK K y0 :=
  exp_kernel_limit hK γ y0

/-- For every `y0`, the exponential sum at `y0` exceeds `c k(0)` by at most the error. -/
theorem limit_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a : ℝ → ℝ} {u0 : ℝ} (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u)
    (hint : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0))
    {c σ : ℝ}
    (hG : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ t : ℝ, |t| ≤ T →
      lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
        σ / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y0 : ℝ) :
    σ * (Ssum k Q y0).re - c * k 0 ≤ errB a K k Q T u0 c σ y0 := by
  obtain ⟨Lim, hLimdef⟩ : ∃ L : ℂ, L = c * Pint0 K 0 y0 - σ * ∑ γ ∈ Q, res γ * Pint0 K γ y0 -
      σ * ((1 / (2 * Real.pi)) * RPhi T k Q y0) := ⟨_, rfl⟩
  have hlim : Tendsto (fun ε : ℝ => (c : ℂ) * Pint K 0 ε y0 -
      σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 - σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0))
      (𝓝[>] 0) (𝓝 Lim) := by
    rw [hLimdef]
    exact (((Pint_tendsto hK 0 y0).const_mul (c : ℂ)).sub
      ((tendsto_finsetSum Q fun γ _ => (Pint_tendsto hK γ y0).const_mul (res γ)).const_mul
        (σ : ℂ))).sub
      (((Phi_segment_tendsto hK hQ hRH y0).const_mul (1 / (2 * (Real.pi : ℂ)))).const_mul (σ : ℂ))
  have hre := (Complex.continuous_re.tendsto Lim).comp hlim
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -E0 a K u0 y0 ≤ ((c : ℂ) * Pint K 0 ε y0 -
      σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 - σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0)).re := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε hε4
    have hε' : (0 : ℝ) < ε := hε
    have hε4' : ε ≤ 1 / 4 := hε4
    rw [← kernel_identity hK hε' (hint ε hε') (hG ε hε' hε4') y0, Complex.ofReal_re]
    exact kernel_lower_bound hK hu0 hpos hε' (hint ε hε') y0
  have h1 : -E0 a K u0 y0 ≤ Lim.re := ge_of_tendsto hre hev
  have hD : ∀ γ, ‖Pint0 K γ y0 - eexp γ y0 * k γ‖ ≤ tailK K y0 := fun γ => Pint0_bound hK γ y0
  obtain ⟨Err, hErrdef⟩ : ∃ E : ℂ, E = c * (Pint0 K 0 y0 - eexp 0 y0 * k 0) -
      σ * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ) -
      σ * ((1 / (2 * Real.pi)) * RPhi T k Q y0) := ⟨_, rfl⟩
  have hLim : Lim = ((c * k 0 : ℝ) : ℂ) - σ * Ssum k Q y0 + Err := by
    have hs : (∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)) =
        (∑ γ ∈ Q, res γ * Pint0 K γ y0) - Ssum k Q y0 := by
      rw [Ssum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun γ _ => by ring
    rw [hLimdef, hErrdef, hs, eexp_zero]; push_cast; ring
  have t0 : 0 ≤ tailK K y0 := (norm_nonneg _).trans (hD 0)
  have hErr : ‖Err‖ ≤ (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖) * tailK K y0 +
      |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := by
    have e1 : ‖(c : ℂ) * (Pint0 K 0 y0 - eexp 0 y0 * k 0)‖ ≤ |c| * tailK K y0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hD 0) (abs_nonneg _)
    have e2 : ‖(σ : ℂ) * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)‖ ≤
        |σ| * ((∑ γ ∈ Q, ‖res γ‖) * tailK K y0) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun γ _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD γ) (norm_nonneg _)
    have e3 : ‖(σ : ℂ) * ((1 / (2 * Real.pi)) * RPhi T k Q y0)‖ =
        |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one_div_two_pi, mul_assoc]
    rw [hErrdef]
    calc _ ≤ ‖(c : ℂ) * (Pint0 K 0 y0 - eexp 0 y0 * k 0)‖ +
          ‖(σ : ℂ) * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)‖ +
          ‖(σ : ℂ) * ((1 / (2 * Real.pi)) * RPhi T k Q y0)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ |c| * tailK K y0 + |σ| * ((∑ γ ∈ Q, ‖res γ‖) * tailK K y0) +
          |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := add_le_add (add_le_add e1 e2) e3.le
      _ = _ := by ring
  have hre2 : Lim.re = c * k 0 - σ * (Ssum k Q y0).re + Err.re := by
    rw [hLim]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hErr' : Err.re ≤ ‖Err‖ := Complex.re_le_norm _
  unfold errB
  linarith

/-- **Ingham's inequality with a band-limited kernel.** -/
theorem ingham_core {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a : ℝ → ℝ} {u0 : ℝ} (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u)
    (hint : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0))
    {c σ : ℝ}
    (hG : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ t : ℝ, |t| ≤ T →
      lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
        σ / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y : ℝ) :
    σ * (Ssum k Q y).re ≤ c * k 0 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨gap, hgapdef⟩ : ∃ g : ℝ, g = σ * (Ssum k Q y).re - c * k 0 := ⟨_, rfl⟩
  have hgap : 0 < gap := by rw [hgapdef]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ γ ∈ Q, |k γ| * ‖res γ‖ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMdef]; exact Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hd : 0 < |σ| * M + 1 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = gap / (2 * (|σ| * M + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hδ : Tendsto (errB a K k Q T u0 c σ) atTop (𝓝 0) := by
    have h1 := E0_tendsto hK zero_le_one (hint 1 one_pos) u0
    have h2 := (tailK_tendsto hK).const_mul (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖)
    have h3 := ((Phi_segment_RL (T := T) k Q).norm).const_mul (|σ| * (1 / (2 * Real.pi)))
    have h4 := (h1.add h2).add h3
    simp only [norm_zero, mul_zero, add_zero] at h4
    exact h4
  have hshift : Tendsto (fun n : ℕ => y + (n : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop ⌈b - y⌉₊).mono fun n hn => by
      have := Nat.ceil_le.mp hn; linarith
  have hev := (tendsto_order.1 (hδ.comp hshift)).2 (gap / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hper⟩ := exists_almost_period Q hη N0
  have hb := limit_bound hK hQ hRH hu0 hpos hint hG (y + n)
  have hδn : errB a K k Q T u0 c σ (y + n) < gap / 2 := hN0 n hn
  have hSdiff : ‖Ssum k Q (y + n) - Ssum k Q y‖ ≤ M * η := by
    rw [Ssum, Ssum, ← Finset.sum_sub_distrib, hMdef, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
    have e : eexp γ (y + n) - eexp γ y = eexp γ y * (cexp (I * γ * n) - 1) := by
      simp only [eexp]
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have e' : (k γ : ℂ) * (res γ * eexp γ (y + n)) - k γ * (res γ * eexp γ y) =
        k γ * (res γ * (eexp γ (y + n) - eexp γ y)) := by ring
    rw [e', e, norm_mul, norm_mul, norm_mul, norm_eexp, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hper γ hγ).le (by positivity)
  have hre : σ * (Ssum k Q y).re - σ * (Ssum k Q (y + n)).re ≤ |σ| * (M * η) := by
    have h1 : |(Ssum k Q (y + n) - Ssum k Q y).re| ≤ ‖Ssum k Q (y + n) - Ssum k Q y‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have e : σ * (Ssum k Q y).re - σ * (Ssum k Q (y + n)).re =
        σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re) := by ring
    rw [e]
    calc σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re)
        ≤ |σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re)| := le_abs_self _
      _ = |σ| * |(Ssum k Q (y + n)).re - (Ssum k Q y).re| := by rw [abs_mul, abs_neg]
      _ ≤ |σ| * (M * η) := mul_le_mul_of_nonneg_left (h1.trans hSdiff) (abs_nonneg _)
  have hηb : |σ| * (M * η) < gap / 2 := by
    have e : |σ| * (M * η) = (|σ| * M) / (|σ| * M + 1) * (gap / 2) := by
      rw [hηdef]; field_simp
    have h1 : (|σ| * M) / (|σ| * M + 1) < 1 := (div_lt_one hd).mpr (by linarith)
    rw [e]
    nlinarith
  have hcast : ((y + n : ℝ)) = y + (n : ℝ) := rfl
  linarith

end MertensDisproof
