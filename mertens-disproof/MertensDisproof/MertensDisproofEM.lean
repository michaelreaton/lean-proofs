module

public import MertensDisproof.MertensDisproofPoles

@[expose] public section

/-!
# Euler–Maclaurin summation for the Riemann zeta function

For `N ≥ 1`, `M ≥ 1` and `Re s > 1 - M`, `s ≠ 1`:

`ζ(s) = ∑_{n<N} n^{-s} + N^{1-s}/(s-1) + N^{-s}/2 + ∑_{m=2}^{M} (B_m/m!) (s)_{m-1} N^{-s-m+1}
        - ((s)_M / M!) ∫_N^∞ B̃_M(x) x^{-s-M} dx`,

with an explicit bound for the remainder.
-/

namespace MertensDisproof

open Complex MeasureTheory Filter Topology Set

/-- The periodic Bernoulli function `B̃_m(x) = B_m({x})`. -/
noncomputable def Bt (m : ℕ) (x : ℝ) : ℝ := bernoulliFun m (Int.fract x)

/-- A crude bound for `|B_m(x)|` on `[0,1]`. -/
noncomputable def betaB (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), |(bernoulli i : ℝ)| * (m.choose i)

theorem betaB_nonneg (m : ℕ) : 0 ≤ betaB m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem abs_bernoulliFun_le (m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |bernoulliFun m x| ≤ betaB m := by
  unfold bernoulliFun betaB
  rw [Polynomial.bernoulli, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, abs_mul]
  have hx : |x ^ (m - i)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (by rw [abs_of_nonneg h0]; exact h1)
  have hc : |(algebraMap ℚ ℝ) (bernoulli i * (m.choose i))| = |(bernoulli i : ℝ)| * m.choose i := by
    simp [abs_mul]
  rw [hc]
  calc |(bernoulli i : ℝ)| * (m.choose i) * |x ^ (m - i)|
      ≤ |(bernoulli i : ℝ)| * (m.choose i) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := mul_one _

theorem abs_Bt_le (m : ℕ) (x : ℝ) : |Bt m x| ≤ betaB m :=
  abs_bernoulliFun_le m (Int.fract_nonneg x) (Int.fract_lt_one x).le

theorem measurable_Bt (m : ℕ) : Measurable (Bt m) :=
  (continuous_bernoulliFun (k := m)).measurable.comp measurable_fract

/-- The remainder integral `∫_N^∞ B̃_m(x) x^{-s-m} dx`. -/
noncomputable def Rem (N m : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (N : ℝ), (Bt m x : ℂ) * (x : ℂ) ^ (-s - m)

theorem Rem_integrable {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    IntegrableOn (fun x : ℝ => (Bt m x : ℂ) * (x : ℂ) ^ (-s - m)) (Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hre : (-s - (m : ℂ)).re < -1 := by simp; linarith
  have h1 := integrableOn_Ioi_cpow_of_lt hre hN0
  exact Integrable.bdd_mul (c := betaB m) h1
    (Complex.measurable_ofReal.comp (measurable_Bt m)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_Bt_le m x)

theorem norm_Rem_le {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    ‖Rem N m s‖ ≤ betaB m * ((N : ℝ) ^ (1 - s.re - m) / (s.re + m - 1)) := by
  unfold Rem
  refine (norm_integral_le_integral_norm _).trans ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (-s.re - m) < -1 := by linarith
  have hint := integral_Ioi_rpow_of_lt ha hN0
  have hI : IntegrableOn (fun t : ℝ => t ^ (-s.re - m)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha hN0
  calc ∫ x in Ioi (N : ℝ), ‖(Bt m x : ℂ) * (x : ℂ) ^ (-s - m)‖
      ≤ ∫ x in Ioi (N : ℝ), betaB m * x ^ (-s.re - m) := by
        refine setIntegral_mono_on (Rem_integrable hN hs).norm (hI.const_mul _) measurableSet_Ioi
          fun x hx => ?_
        have hx0 : 0 < x := hN0.trans hx
        have hre : (-s - (m : ℂ)).re = -s.re - m := by simp
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
        exact mul_le_mul_of_nonneg_right (abs_Bt_le m x) (Real.rpow_nonneg hx0.le _)
    _ = betaB m * ((N : ℝ) ^ (1 - s.re - m) / (s.re + m - 1)) := by
        rw [integral_const_mul, hint]
        congr 1
        rw [show (-s.re - (m : ℝ) + 1) = 1 - s.re - m by ring, neg_div, ← div_neg]
        congr 1; ring

theorem Rem_differentiableAt {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    DifferentiableAt ℂ (Rem N m) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℝ → ℂ := (Ioi (N : ℝ)).indicator (fun x => (Bt m x : ℂ)) with hg
  have hR : Rem N m = fun z => mellin g (-z - m + 1) := by
    funext z
    unfold Rem mellin
    have e : ∀ x : ℝ, (x : ℂ) ^ (-z - m + 1 - 1) • g x =
        (Ioi (N : ℝ)).indicator (fun x : ℝ => (Bt m x : ℂ) * (x : ℂ) ^ (-z - m)) x := by
      intro x
      by_cases hx : x ∈ Ioi (N : ℝ)
      · rw [hg, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm,
          add_sub_cancel_right]
      · rw [hg, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioi (N : ℝ) = Ioi (N : ℝ) from
        inter_eq_right.mpr (Ioi_subset_Ioi (Nat.cast_nonneg N))]
  have hgm : Measurable g :=
    (Complex.measurable_ofReal.comp (measurable_Bt m)).indicator measurableSet_Ioi
  have hgb : ∀ x : ℝ, ‖g x‖ ≤ betaB m := by
    intro x
    by_cases hx : x ∈ Ioi (N : ℝ)
    · rw [hg, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_Bt_le m x
    · rw [hg, indicator_of_notMem hx, norm_zero]; exact betaB_nonneg m
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    (((continuous_const (y := betaB m)).locallyIntegrable (μ := volume)).mono
      hgm.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (betaB_nonneg m)]; exact hgb x)).locallyIntegrableOn _
  have htop : g =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (betaB m) (Eventually.of_forall fun x => ?_)
    simpa using hgb x
  have hbot : g =O[𝓝[>] 0] (fun x : ℝ => x ^ (-((-s - m + 1).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN0)] with x hx
    have hx' : x ∉ Ioi (N : ℝ) := by
      simp only [mem_Ioi, not_lt]; exact le_of_lt hx
    rw [hg, indicator_of_notMem hx', norm_zero, zero_mul]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s - m + 1) hloc htop
    (by simp; linarith) hbot (by linarith)
  rw [hR]
  have hlin : DifferentiableAt ℂ (fun z : ℂ => -z - m + 1) s := by fun_prop
  exact DifferentiableAt.comp (g := mellin g) (f := fun z : ℂ => -z - m + 1) s hd hlin

/-! ### The recursion -/

theorem continuous_Bt {m : ℕ} (hm : m ≠ 1) : Continuous (Bt m) :=
  ((continuous_bernoulliFun (k := m)).continuousOn (s := Icc 0 1)).comp_fract''
    (bernoulliFun_endpoints_eq_of_ne_one hm).symm

theorem hasDerivAt_Bt (m : ℕ) {x : ℝ} (hx : x ∉ range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (Bt (m + 1)) ((m + 1 : ℝ) * Bt m x) x := by
  have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨⌊x⌋, h⟩
  have hev : ∀ᶠ y in 𝓝 x, Bt (m + 1) y = bernoulliFun (m + 1) (y - ⌊x⌋) := by
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one x)] with y hy
    have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    rw [Bt, ← Int.self_sub_floor, hfl]
  have h1 := (hasDerivAt_bernoulliFun (m + 1) (x - ⌊x⌋)).comp x ((hasDerivAt_id x).sub_const _)
  have h2 : HasDerivAt (fun y : ℝ => bernoulliFun (m + 1) (y - ⌊x⌋)) ((m + 1 : ℝ) * Bt m x) x := by
    have e : ((m + 1 : ℕ) : ℝ) * bernoulliFun (m + 1 - 1) (x - ⌊x⌋) * 1 = (m + 1 : ℝ) * Bt m x := by
      rw [mul_one, Nat.add_sub_cancel, Bt, Int.self_sub_floor]; push_cast; ring
    rw [← e]; exact h1
  exact h2.congr_of_eventuallyEq hev

theorem hasDerivAt_ofReal_cpow {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h := (hasDerivAt_ofReal_cpow_const' (r := c - 1) hx.ne'
    (by intro h; apply hc; linear_combination h)).mul_const c
  have e : (fun y : ℝ => (y : ℂ) ^ (c - 1 + 1) / (c - 1 + 1) * c) = fun y : ℝ => (y : ℂ) ^ c := by
    funext y; rw [sub_add_cancel, div_mul_cancel₀ _ hc]
  rw [e] at h
  rw [mul_comm]; exact h

theorem Rem_succ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re + m) :
    Rem N m s = -((bernoulli (m + 1) : ℚ) : ℂ) * ((N : ℂ) ^ (-s - m)) / (m + 1) +
      (s + m) / (m + 1) * Rem N (m + 1) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hc0 : (-s - (m : ℂ)) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have hs' : 1 < s.re + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  set G : ℝ → ℂ := fun x => (Bt (m + 1) x : ℂ) * (x : ℂ) ^ (-s - m) / (m + 1) with hG
  set G' : ℝ → ℂ := fun x => (Bt m x : ℂ) * (x : ℂ) ^ (-s - m) -
    (s + m) / (m + 1) * ((Bt (m + 1) x : ℂ) * (x : ℂ) ^ (-s - ((m + 1 : ℕ) : ℂ))) with hG'
  have hderiv : ∀ x : ℝ, 0 < x → x ∉ range (Int.cast : ℤ → ℝ) → HasDerivAt G (G' x) x := by
    intro x hx0 hx
    have hB : HasDerivAt (fun y : ℝ => (Bt (m + 1) y : ℂ)) (((m + 1 : ℝ) * Bt m x : ℝ) : ℂ) x :=
      (hasDerivAt_Bt m hx).ofReal_comp
    have hP := hasDerivAt_ofReal_cpow hc0 hx0
    have h := (hB.mul hP).div_const ((m : ℂ) + 1)
    convert h using 1
    simp only [hG']
    have e : (-s - ((m + 1 : ℕ) : ℂ)) = -s - m - 1 := by push_cast; ring
    rw [e]
    push_cast
    field_simp
    ring
  have hcontB : Continuous fun x : ℝ => (Bt (m + 1) x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_Bt (by omega))
  have hcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b x hx
    have hx0 : 0 < x := lt_of_lt_of_le hN0 hx.1
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s - (m : ℂ))) x :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')
    exact ((hcontB.continuousAt.mul h1).div_const _).continuousWithinAt
  have hint : IntegrableOn G' (Ioi (N : ℝ)) :=
    (Rem_integrable hN hs).sub ((Rem_integrable hN hs').const_mul _)
  have hftc : ∀ b : ℝ, (N : ℝ) ≤ b → ∫ x in (N : ℝ)..b, G' x = G b - G N := by
    intro b hb
    refine integral_eq_of_hasDerivAt_off_countable_of_le G G' hb
      (countable_range _) (hcont b) (fun x hx => hderiv x (hN0.trans hx.1.1) hx.2) ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have hpos : 0 < s.re + m := by linarith
    have ht : Tendsto (fun b : ℝ => betaB (m + 1) / (m + 1) * b ^ (-(s.re + m))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hpos).const_mul (betaB (m + 1) / (m + 1))
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hre : (-s - (m : ℂ)).re = -(s.re + m) := by simp; ring
    have hn : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hG, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hb, hre, hn, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_Bt_le (m + 1) b) (Real.rpow_nonneg hb.le _)) (by positivity)
  have hlim2 : Tendsto (fun b : ℝ => G b - G N) atTop (𝓝 (0 - G N)) := hG0.sub_const _
  have heq : ∫ x in Ioi (N : ℝ), G' x = 0 - G N :=
    tendsto_nhds_unique (hlim1.congr' ((eventually_ge_atTop (N : ℝ)).mono hftc)) hlim2
  have hsplit : ∫ x in Ioi (N : ℝ), G' x = Rem N m s - (s + m) / (m + 1) * Rem N (m + 1) s := by
    rw [hG', integral_sub (Rem_integrable hN hs) ((Rem_integrable hN hs').const_mul _),
      integral_const_mul]
    rfl
  have hGN : G N = ((bernoulli (m + 1) : ℚ) : ℂ) * ((N : ℂ) ^ (-s - m)) / (m + 1) := by
    have hB : Bt (m + 1) (N : ℝ) = ((bernoulli (m + 1) : ℚ) : ℝ) := by
      rw [Bt, Int.fract_natCast, bernoulliFun_eval_zero]
    simp only [hG, hB]
    push_cast
    rfl
  rw [hsplit, hGN] at heq
  linear_combination heq

/-! ### The first-level formula -/

theorem tail_formula {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + N * (N : ℂ) ^ (-s) / (s - 1) +
      (N : ℂ) ^ (-s) / 2 - s * Rem N 1 s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  set f : ℕ → ℂ := fun n => if N ≤ n then 1 else 0 with hf
  set g : ℕ → ℂ := fun n => if N ≤ n then 0 else 1 with hg
  have hfb : ∀ n, ‖f n‖ ≤ 1 := fun n => by simp only [hf]; split_ifs <;> simp
  have hgb : ∀ n, ‖g n‖ ≤ 1 := fun n => by simp only [hg]; split_ifs <;> simp
  have hfS : LSeriesSummable f s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hfb n) hs
  have hgS : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hgb n) hs
  have hsum : riemannZeta s = LSeries g s + LSeries f s := by
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_add hgS hfS]
    refine LSeries_congr (fun {n} _ => ?_) s
    simp only [Pi.one_apply, Pi.add_apply, hf, hg]; split_ifs <;> simp
  have hLg : LSeries g s = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
    unfold LSeries
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
      have hNn : N ≤ n := by simpa using hn
      simp [LSeries.term, hg, hNn])]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp only [LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Ico.mp hn
    rw [LSeries.term_of_ne_zero (by omega), hg]
    have hnN : ¬ N ≤ n := by omega
    simp only [hnN, ↓reduceIte]
    rw [one_div, Complex.cpow_neg]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k = ((n + 1 - N : ℕ) : ℂ) := by
    intro n
    simp only [hf]
    rw [Finset.sum_boole]
    congr 1
    have hfil : (Finset.Icc 1 n).filter (fun k => N ≤ k) = Finset.Icc N n := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, Nat.card_Icc]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [hpart, Real.rpow_one, Complex.norm_natCast, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast (by omega : n + 1 - N ≤ n)
  have hL := LSeries_eq_mul_integral f zero_le_one hs hfS hO
  have hI : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
      N * (N : ℂ) ^ (-s) / (s - 1) - (N - 1 / 2) * ((N : ℂ) ^ (-s) / s) - Rem N 1 s := by
    set h' : ℝ → ℂ := fun t => ((t : ℂ) - N + 1 / 2 - (Bt 1 t : ℂ)) * (t : ℂ) ^ (-(s + 1)) with hh'
    have hae : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) = (Ioi (N : ℝ)).indicator h' t := by
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({(N : ℝ)} : Set ℝ) :=
        (countable_singleton (N : ℝ)).ae_notMem volume
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (hne.mono fun t htN ht1 => ?_)
      have htN' : t ≠ (N : ℝ) := by simpa using htN
      have ht1' : (1 : ℝ) < t := ht1
      rw [hpart]
      rcases lt_or_gt_of_ne htN' with hlt | hgt
      · have hfl : ⌊t⌋₊ < N := (Nat.floor_lt (by linarith)).mpr hlt
        have hz : ⌊t⌋₊ + 1 - N = 0 := by omega
        rw [indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact hlt.le), hz]
        simp
      · have ht0 : (0 : ℝ) ≤ t := by linarith
        have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor hgt.le
        rw [indicator_of_mem (mem_Ioi.mpr hgt), hh']
        congr 1
        have h1 : ((⌊t⌋₊ + 1 - N : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 - N := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
          have h3 : ((⌊t⌋₊ : ℤ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by rw [Int.natCast_floor_eq_floor ht0]
          rw [Int.cast_natCast] at h3
          rw [h3, ← Int.self_sub_floor]; ring
        have h4 : Bt 1 t = Int.fract t - 1 / 2 := by rw [Bt, bernoulliFun_one]
        have hR : ((⌊t⌋₊ + 1 - N : ℕ) : ℝ) = t - N + 1 / 2 - Bt 1 t := by
          rw [h1, h2, h4]; ring
        rw [show ((⌊t⌋₊ + 1 - N : ℕ) : ℂ) = (((⌊t⌋₊ + 1 - N : ℕ) : ℝ) : ℂ) from
          (Complex.ofReal_natCast _).symm, hR]
        push_cast; ring
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by exact_mod_cast hN : (1 : ℝ) ≤ N))]
    have e1 : ∀ t ∈ Ioi (N : ℝ), h' t = (t : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (t : ℂ) ^ (-(s + 1)) -
        (Bt 1 t : ℂ) * (t : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN0.trans ht).ne'
      have hp : (t : ℂ) ^ (-s) = t * (t : ℂ) ^ (-(s + 1)) := by
        have : (-s : ℂ) = 1 + -(s + 1) := by ring
        rw [this, Complex.cpow_add _ _ ht0, Complex.cpow_one]
      have he : (-s - ((1 : ℕ) : ℂ)) = -(s + 1) := by push_cast; ring
      rw [hh', he, hp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi e1]
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) hN0
    have hi2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) hN0
    have hi3 := Rem_integrable (m := 1) hN (s := s) (by push_cast; linarith)
    have hR : ∫ t in Ioi (N : ℝ), (Bt 1 t : ℂ) * (t : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) = Rem N 1 s := rfl
    have hi12 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) -
        ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) := hi1.sub (hi2.const_mul _)
    have a1 : ∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)) -
        (Bt 1 x : ℂ) * (x : ℂ) ^ (-s - ((1 : ℕ) : ℂ))) =
        (∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)))) -
          ∫ x in Ioi (N : ℝ), (Bt 1 x : ℂ) * (x : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) :=
      integral_sub hi12 hi3
    have a2 : ∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1))) =
        (∫ x in Ioi (N : ℝ), (x : ℂ) ^ (-s)) -
          ∫ x in Ioi (N : ℝ), ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)) :=
      integral_sub hi1 (hi2.const_mul _)
    rw [a1, a2, integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) hN0,
      integral_Ioi_cpow_of_lt (by simp; linarith) hN0, hR]
    have hx1 : (N : ℂ) ^ (-s + 1) = N * (N : ℂ) ^ (-s) := by
      rw [Complex.cpow_add _ _ hNc, Complex.cpow_one, mul_comm]
    have hx2 : (-(s + 1) + 1 : ℂ) = -s := by ring
    simp only [Complex.ofReal_natCast]
    rw [hx2, hx1]
    field_simp
    ring
  rw [hsum, hLg, hL, hI]
  field_simp
  ring

/-! ### Higher levels -/

/-- The rising factorial `s (s+1) ⋯ (s+M-1)`. -/
noncomputable def Ppoly (M : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range M, (s + j)

/-- The `m`-th Euler–Maclaurin correction term. -/
noncomputable def Tterm (N m : ℕ) (s : ℂ) : ℂ :=
  ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * Ppoly (m - 1) s *
    ((N : ℂ) ^ (-s) / (N : ℂ) ^ (m - 1))

/-- The main part of the Euler–Maclaurin formula. -/
noncomputable def EMmain (N M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + N * (N : ℂ) ^ (-s) / (s - 1) + (N : ℂ) ^ (-s) / 2 +
    ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m s

theorem EM_of_one_lt {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction M, hM using Nat.le_induction with
  | base =>
    unfold EMmain Ppoly
    rw [tail_formula hN hs]
    simp only [Finset.Ico_self, Finset.sum_empty, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, add_zero, Nat.factorial_one, Nat.cast_one, div_one]
  | succ M hM ih =>
    have hrec := Rem_succ hN hM (s := s) (by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith)
    have hpow : (N : ℂ) ^ (-s - (M : ℂ)) = (N : ℂ) ^ (-s) / (N : ℂ) ^ M := by
      rw [Complex.cpow_sub _ _ hNc, Complex.cpow_natCast]
    have hE : EMmain N (M + 1) s = EMmain N M s + Tterm N (M + 1) s := by
      unfold EMmain
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 1)]; ring
    have hP : Ppoly (M + 1) s = Ppoly M s * (s + M) := by
      unfold Ppoly; rw [Finset.prod_range_succ]
    have hT : Tterm N (M + 1) s = ((bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1).factorial : ℂ) *
        Ppoly M s * ((N : ℂ) ^ (-s) / (N : ℂ) ^ M) := by
      unfold Tterm; rw [Nat.add_sub_cancel]
    have hfac : (((M + 1).factorial : ℕ) : ℂ) = ((M : ℂ) + 1) * (M.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hM1 : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
    have hMf : ((M.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
    have hNM : (N : ℂ) ^ M ≠ 0 := pow_ne_zero _ hNc
    rw [ih, hE, hP, hT, hfac, hrec, hpow]
    field_simp
    ring

theorem Ppoly_differentiable (M : ℕ) : Differentiable ℂ (Ppoly M) := by
  induction M with
  | zero =>
    have h : Ppoly 0 = fun _ => 1 := by funext s; simp [Ppoly]
    rw [h]; exact differentiable_const 1
  | succ M ih =>
    have h : Ppoly (M + 1) = fun s => Ppoly M s * (s + M) := by
      funext s; unfold Ppoly; rw [Finset.prod_range_succ]
    rw [h]; exact ih.mul (differentiable_id.add_const _)

theorem cpow_neg_differentiable {n : ℕ} (hn : n ≠ 0) :
    Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
  differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))

theorem Tterm_differentiable {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : Differentiable ℂ (Tterm N m) := by
  have h : Tterm N m = fun s => ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * Ppoly (m - 1) s *
      ((N : ℂ) ^ (-s) / (N : ℂ) ^ (m - 1)) := rfl
  rw [h]
  exact ((differentiable_const _).mul (Ppoly_differentiable _)).mul
    ((cpow_neg_differentiable (by omega)).div_const _)

/-- `(z - 1)` times the right-hand side of the Euler–Maclaurin formula. -/
noncomputable def EMR (N M : ℕ) (z : ℂ) : ℂ :=
  (z - 1) * (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (-z) / 2 +
    ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m z - Ppoly M z / (M.factorial : ℂ) * Rem N M z) +
    N * (N : ℂ) ^ (-z)

theorem EMR_differentiableAt {N M : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 1 < z.re + M) :
    DifferentiableAt ℂ (EMR N M) z := by
  have hw : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (-z)) z :=
    (cpow_neg_differentiable (by omega)) z
  have h1 : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z)) z :=
    DifferentiableAt.fun_sum fun n hn =>
      (cpow_neg_differentiable (by have := Finset.mem_Ico.mp hn; omega)) z
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m z) z :=
    DifferentiableAt.fun_sum fun m _ => (Tterm_differentiable hN m) z
  have h3 : DifferentiableAt ℂ (fun z : ℂ => Ppoly M z / (M.factorial : ℂ) * Rem N M z) z :=
    ((Ppoly_differentiable M z).div_const _).mul (Rem_differentiableAt hN hz)
  have h4 : DifferentiableAt ℂ (fun z : ℂ => z - 1) z := differentiableAt_id.sub_const 1
  exact (h4.mul (((h1.add (hw.div_const 2)).add h2).sub h3)).add ((differentiableAt_const _).mul hw)

/-- **Euler–Maclaurin formula for ζ**, valid for `Re s > 1 - M`. -/
theorem EM_formula {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 1 - (M : ℝ) < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s = EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s := by
  set Ω : Set ℂ := {z : ℂ | 1 - (M : ℝ) < z.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt (1 - (M : ℝ))).isPreconnected
  have hRd : DifferentiableOn ℂ (EMR N M) Ω := fun z hz =>
    (EMR_differentiableAt hN (by have : 1 - (M : ℝ) < z.re := hz; linarith)).differentiableWithinAt
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h2 : (2 : ℂ) ∈ Ω := by
    show 1 - (M : ℝ) < (2 : ℂ).re
    simp; linarith
  have hev : zeta1 =ᶠ[𝓝 (2 : ℂ)] EMR N M := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zeta1_of_ne hz1, EM_of_one_lt hN hM hz', EMR, EMmain]
    field_simp
    ring
  have heq := (zeta1_differentiable.differentiableOn.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hΩo) hΩc h2 hev
  have hsΩ : s ∈ Ω := hs
  have h := heq hsΩ
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have key : (s - 1) * riemannZeta s =
      (s - 1) * (EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s) := by
    rw [← zeta1_of_ne hs1, h, EMR, EMmain]
    field_simp
    ring
  exact mul_left_cancel₀ hs1' key

/-- The Euler–Maclaurin approximation with an explicit error bound. -/
theorem zeta_EM_bound {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : 1 - (M : ℝ) < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - EMmain N M s‖ ≤ (∏ j ∈ Finset.range M, ‖s + j‖) / (M.factorial : ℝ) *
      (betaB M * ((N : ℝ) ^ (1 - s.re - M) / (s.re + M - 1))) := by
  rw [EM_formula hN hM hs hs1, sub_sub_cancel_left, norm_neg, norm_mul, norm_div, Ppoly,
    norm_prod, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_Rem_le hN (by linarith))
    (div_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

end MertensDisproof
