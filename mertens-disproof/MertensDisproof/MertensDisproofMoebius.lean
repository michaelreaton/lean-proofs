module

public import MertensDisproof.MertensDisproofCore

@[expose] public section

/-!
# Application to the Mertens function

If `|M(x)| ≤ c √x` for all large `x`, then for a complete list `Q` of zero ordinates up to height
`T` and every real `y`, the Fejér-weighted exponential sum over the zeros has real part of
absolute value at most `c`.
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-- Partial sums of the Möbius function. -/
def mertensNat (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

/-- The Mertens function `M(x) = ∑_{n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n

/-- The Mertens conjecture: `|M(x)| < √x` for all real `x > 1`. -/
def MertensConjecture : Prop := ∀ x : ℝ, 1 < x → |(mertens x : ℝ)| < √x

theorem mertens_eq (x : ℝ) : mertens x = mertensNat ⌊x⌋₊ := rfl

theorem abs_mertensNat_le (n : ℕ) : |(mertensNat n : ℝ)| ≤ n := by
  unfold mertensNat
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ k ∈ Finset.Icc 1 n, |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := fun k _ => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (Finset.sum_le_sum h).trans ?_
  simp

theorem abs_mertens_le {x : ℝ} (hx : 0 ≤ x) : |(mertens x : ℝ)| ≤ x :=
  (abs_mertensNat_le ⌊x⌋₊).trans (Nat.floor_le hx)

theorem measurable_mertens : Measurable fun t : ℝ => (mertens t : ℝ) :=
  (measurable_from_nat (f := fun n : ℕ => (mertensNat n : ℝ))).comp Nat.measurable_floor

/-- `∫_1^∞ M(x) x^{-s-1} dx`. -/
noncomputable def FM (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-(s + 1))

theorem FM_of_one_lt {s : ℂ} (hs : 1 < s.re) : FM s = 1 / (s * riemannZeta s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖)
      =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have h : ∀ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := fun k _ => by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    refine (Finset.sum_le_sum h).trans ?_
    simp
  have h1 := LSeries_eq_mul_integral' (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
    zero_le_one hs hO
  have h2 := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h2
  have h3 : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊,
      ((ArithmeticFunction.moebius k : ℤ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) = FM s := by
    unfold FM mertens; simp only [Int.cast_sum]
  rw [h3] at h1
  rw [h1] at h2
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  field_simp
  linear_combination h2

theorem FM_differentiableOn {C : ℝ} (hC : ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ C * √x) :
    DifferentiableOn ℂ FM {s : ℂ | 1 / 2 < s.re} := by
  set g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t => (mertens t : ℂ)) with hg
  have hFM : FM = fun s => mellin g (-s) := by
    funext s
    unfold FM mellin
    have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • g t =
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => (mertens t : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
      intro t
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · rw [hg, indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
      · rw [hg, indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 from inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have hmc : Measurable fun t : ℝ => (mertens t : ℂ) :=
    (measurable_from_nat (f := fun n : ℕ => (mertensNat n : ℂ))).comp Nat.measurable_floor
  have hgm : Measurable g := hmc.indicator measurableSet_Ioi
  have hgb : ∀ t : ℝ, ‖g t‖ ≤ ‖t‖ := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [hg, indicator_of_mem ht, Complex.norm_intCast, Real.norm_eq_abs]
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (lt_trans zero_lt_one ht)
      exact (abs_mertens_le ht0).trans (le_abs_self t)
    · rw [hg, indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    ((continuous_id.locallyIntegrable (μ := volume)).mono hgm.aestronglyMeasurable
      (Eventually.of_forall hgb)).locallyIntegrableOn _
  have htop : g =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2) : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (lt_trans zero_lt_one ht)
    rw [hg, indicator_of_mem (mem_Ioi.mpr ht), Complex.norm_intCast, neg_neg,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), ← Real.sqrt_eq_rpow]
    exact hC t ht.le
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  have hbot : g =O[𝓝[>] 0] (fun t : ℝ => t ^ (-((-s).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with t ht
    have ht' : t ∉ Ioi (1 : ℝ) := by
      simp only [mem_Ioi, not_lt]; exact le_of_lt ht
    rw [hg, indicator_of_notMem ht', norm_zero, zero_mul]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by rw [Complex.neg_re]; linarith) hbot (by linarith)
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [hFM]
  exact hd.comp s differentiable_neg.differentiableAt

/-- Under `M(x) = O(√x)`: the Riemann hypothesis, and the transform identity on `Re s > 1/2`. -/
theorem RH_and_FM_of_bound {C : ℝ} (hC : ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ C * √x) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 ∧ FM s = 1 / (s * riemannZeta s) := by
  have h := mellin_identity_extend (FM_differentiableOn hC) (c := 0) (σ := -1) (by norm_num)
    (fun z hz => by rw [FM_of_one_lt hz]; ring) hs hs1
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

/-- `M(e^u) e^{-u/2}`. -/
noncomputable def mfun (u : ℝ) : ℝ := (mertens (Real.exp u) : ℝ) * Real.exp (-(u / 2))

theorem measurable_mfun : Measurable mfun :=
  (measurable_mertens.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp (measurable_id.div_const 2).neg)

theorem lap_mfun (w : ℂ) : lap (fun u => (mfun u : ℂ)) w = FM (1 / 2 + w) := by
  unfold lap FM
  have h := integral_comp_exp_Ioi
    (fun y : ℝ => (mertens y : ℂ) * (y : ℂ) ^ (-(1 / 2 + w + 1))) 0
  rw [Real.exp_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  show (mfun u : ℂ) * cexp (-(w * u)) = Real.exp u •
    ((mertens (Real.exp u) : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (-(1 / 2 + w + 1)))
  have hpow : ((Real.exp u : ℝ) : ℂ) ^ (-(1 / 2 + w + 1)) = cexp (u * (-(1 / 2 + w + 1))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  rw [hpow, Complex.real_smul, mfun]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem abs_mfun_le {C : ℝ} (hC : ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ C * √x) {u : ℝ}
    (hu : 0 ≤ u) : |mfun u| ≤ C := by
  have h1 := hC (Real.exp u) (Real.one_le_exp hu)
  rw [← Real.exp_half] at h1
  rw [mfun, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |(mertens (Real.exp u) : ℝ)| * Real.exp (-(u / 2))
      ≤ C * Real.exp (u / 2) * Real.exp (-(u / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem integrableOn_rexp_neg {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u))) (Ioi 0) := by
  have h := (integrableOn_exp_mul_complex_Ioi (a := -(ε : ℂ)) (by simpa using hε) 0).norm
  refine h.congr (Eventually.of_forall fun u => ?_)
  show ‖cexp (-(ε : ℂ) * u)‖ = Real.exp (-(ε * u))
  rw [Complex.norm_exp]; simp

/-- One-sided inequality for the Mertens function with an arbitrary band kernel. -/
theorem ingham_mertens {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) {C : ℝ} (hC : ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ C * √x)
    {c x0 σ : ℝ} (hx0 : 1 ≤ x0) (hH : ∀ x : ℝ, x0 ≤ x → σ * (mertens x : ℝ) ≤ c * √x) (y : ℝ) :
    σ * (Ssum k Q y).re ≤ c * k 0 := by
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := fun s hs hs1 =>
    (RH_and_FM_of_bound hC hs hs1).1
  have hx0pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0
  have hameas : Measurable fun u : ℝ => c - σ * mfun u :=
    measurable_const.sub (measurable_mfun.const_mul σ)
  have hab : ∀ u : ℝ, 0 < u → ‖c - σ * mfun u‖ ≤ |c| + |σ| * C := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_mfun_le hC hu.le) (abs_nonneg _))
  have hpos : ∀ u : ℝ, Real.log x0 ≤ u → 0 ≤ c - σ * mfun u := by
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
  have hint : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun u => (c - σ * mfun u) * Real.exp (-(ε * u))) (Ioi 0) := fun ε hε =>
    Integrable.bdd_mul (c := |c| + |σ| * C) (integrableOn_rexp_neg hε) hameas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hab u hu))
  refine ingham_core hK hQ hRH (Real.log_nonneg hx0) hpos hint ?_ y
  intro ε hε hε4 t _
  have hw : 0 < ((ε : ℂ) - I * t).re := by simpa using hε
  have hE : IntegrableOn (fun u : ℝ => cexp (-(((ε : ℂ) - I * t) * u))) (Ioi 0) := by
    have hre : (-((ε : ℂ) - I * t)).re < 0 := by simpa using hε
    refine (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun (fun u _ => ?_) measurableSet_Ioi
    show cexp (-((ε : ℂ) - I * t) * u) = cexp (-(((ε : ℂ) - I * t) * u))
    rw [neg_mul]
  have hc1 : Continuous fun u : ℝ => eexp 0 u := by fun_prop
  have hI1 : Integrable (fun u : ℝ => (c : ℂ) * (eexp 0 u * cexp (-(((ε : ℂ) - I * t) * u))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Integrable.bdd_mul (c := 1) hE hc1.aestronglyMeasurable
      (Eventually.of_forall fun u => (norm_eexp 0 u).le)).const_mul _
  have hmm : Measurable fun u : ℝ => (mfun u : ℂ) := Complex.measurable_ofReal.comp measurable_mfun
  have hI2 : Integrable (fun u : ℝ => (σ : ℂ) * ((mfun u : ℂ) * cexp (-(((ε : ℂ) - I * t) * u))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Integrable.bdd_mul (c := C) hE hmm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_mfun_le hC (le_of_lt hu)))).const_mul _
  have hlin : lap (fun u => ((c - σ * mfun u : ℝ) : ℂ)) (ε - I * t) =
      c * lap (eexp 0) (ε - I * t) - σ * lap (fun u => (mfun u : ℂ)) (ε - I * t) := by
    unfold lap
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hI1 hI2]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show ((c - σ * mfun u : ℝ) : ℂ) * cexp (-(((ε : ℂ) - I * t) * u)) =
      (c : ℂ) * (eexp 0 u * cexp (-(((ε : ℂ) - I * t) * u))) -
        (σ : ℂ) * ((mfun u : ℂ) * cexp (-(((ε : ℂ) - I * t) * u)))
    rw [eexp_zero]; push_cast; ring
  have hsw : (1 / 2 : ℂ) + ((ε : ℂ) - I * t) = 1 / 2 + ε - I * t := by ring
  have hs : 1 / 2 < ((1 / 2 : ℂ) + ε - I * t).re := by rw [line_re]; linarith
  have hs1 : ((1 / 2 : ℂ) + ε - I * t) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [line_re, Complex.one_re] at h'
    linarith
  rw [hlin, lap_eexp 0 hw, lap_mfun, hsw, (RH_and_FM_of_bound hC hs hs1).2]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  ring

theorem tri_zero (T : ℝ) : tri T 0 = 1 := by
  simp [tri]

/-- **Two-sided inequality.** If `|M(x)| ≤ c √x` for all `x ≥ x0`, then the Fejér-weighted sum over
the zeros up to height `T` has real part at most `c` in absolute value, for every `y`. -/
theorem mertens_sum_le {T : ℝ} (hT : 0 < T) {Q : Finset ℝ} (hQ : ZeroSet T Q) {c x0 : ℝ}
    (hx0 : 1 ≤ x0) (hH : ∀ x : ℝ, x0 ≤ x → |(mertens x : ℝ)| ≤ c * √x) (y : ℝ) :
    |(Ssum (tri T) Q y).re| ≤ c := by
  have hK := fejer_bandKernel hT
  have hC : ∀ x : ℝ, 1 ≤ x → |(mertens x : ℝ)| ≤ (|c| + x0) * √x := by
    intro x hx
    have hsq : 1 ≤ √x := Real.one_le_sqrt.mpr hx
    have hx0' : (0 : ℝ) ≤ x0 := le_trans zero_le_one hx0
    rcases le_or_gt x0 x with h | h
    · have h1 := hH x h
      have h2 : c * √x ≤ |c| * √x := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      nlinarith [mul_nonneg hx0' (Real.sqrt_nonneg x)]
    · have h1 := abs_mertens_le (le_trans zero_le_one hx)
      nlinarith [mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg x),
        mul_le_mul_of_nonneg_left hsq hx0']
  have h1 := ingham_mertens hK hQ hC hx0 (σ := 1) (c := c)
    (fun x hx => by rw [one_mul]; exact (le_abs_self _).trans (hH x hx)) y
  have h2 := ingham_mertens hK hQ hC hx0 (σ := -1) (c := c)
    (fun x hx => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hH x hx)) y
  rw [tri_zero T, mul_one] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Large values of `|M(x)|/√x` from one large value of the exponential sum. -/
theorem mertens_large_of_witness {T : ℝ} (hT : 0 < T) {Q : Finset ℝ} (hQ : ZeroSet T Q) {c y : ℝ}
    (hy : c < |(Ssum (tri T) Q y).re|) (X : ℝ) :
    ∃ x : ℝ, X < x ∧ c * √x < |(mertens x : ℝ)| := by
  by_contra hcon
  have hH : ∀ x : ℝ, max X 1 + 1 ≤ x → |(mertens x : ℝ)| ≤ c * √x := by
    intro x hx
    by_contra h
    exact hcon ⟨x, by linarith [le_max_left X 1], not_le.mp h⟩
  have := mertens_sum_le hT hQ (by linarith [le_max_right X 1]) hH y
  linarith

/-- The Mertens conjecture fails as soon as the exponential sum exceeds `1` somewhere. -/
theorem not_mertensConjecture_of_witness {T : ℝ} (hT : 0 < T) {Q : Finset ℝ} (hQ : ZeroSet T Q)
    {y : ℝ} (hy : 1 < |(Ssum (tri T) Q y).re|) : ¬ MertensConjecture := by
  intro hM
  obtain ⟨x, hx, hlt⟩ := mertens_large_of_witness hT hQ hy 1
  have := hM x hx
  linarith

end MertensDisproof
