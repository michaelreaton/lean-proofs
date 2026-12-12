import Feigenbaum.FeigenbaumHypCert
import Feigenbaum.FeigenbaumLanfordStatement

/-!
# Lanford's theorem: the proof of `Lanford.LanfordTheorem`

`lanford_theorem` proves the statement of `Feigenbaum/FeigenbaumLanfordStatement.lean` for the project's
doubling operator `T` (`Feigenbaum/FeigenbaumOperator.lean`): existence of the fixed point, the constants
`α` and `δ`, unimodality, the normalisation direction, simplicity of `δ` and hyperbolicity.

`lanford_hyperbolic` is the same result in the project's own vocabulary (`G`, `lam`, `EL`), with
the witnesses named; `lanford_theorem` is a restatement of it.

`lanford_hyperbolic_nbhd` and `lanford_theorem_nbhd` are the same two results with three more
conclusions on a ball round the fixed point (a Lipschitz bound for `T - L`, differentiability
of `T`, invariance of the normalisation); the theorems above are their corollaries.  They feed
the local invariant manifolds (`FeigenbaumUniversality.lean`).

`lanford_hyperbolic_ball` and `lanford_theorem_ball` add the place of the fixed point: it lies
within `105/10²¹` of the rational coefficient list `fbL`.  The four theorems above are their
corollaries; the bound feeds the Schwarzian derivative (`FeigenbaumSchwarzian.lean`).
-/

namespace Feigenbaum

open Set Filter Topology

theorem fn_eq_G : Lanford.fn = G := rfl

theorem scale_eq_lam : Lanford.scale = lam := by
  funext a
  rw [lam_eq_G]
  rfl

theorem analyticOnNhd_G (a : X) : AnalyticOnNhd ℝ (G a) (Icc (-1) 1) := by
  intro x hx
  have h2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hτ : |(2 / 5 : ℝ) * (x ^ 2 - 1)| < 1 :=
    abs_lt.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩
  have ha := analyticAt_evl a hτ
  have hin : AnalyticAt ℝ (fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1)) x := by fun_prop
  exact AnalyticAt.comp (g := fun s => evl s a)
    (f := fun y : ℝ => (2 / 5 : ℝ) * (y ^ 2 - 1)) ha hin

theorem G_even (a : X) (x : ℝ) : G a (-x) = G a x := by
  unfold G
  rw [neg_sq]

theorem G_zero_vec (x : ℝ) : G (0 : X) x = 0 := by
  unfold G evl
  simp

/-- `lanford_hyperbolic_nbhd` together with the place of the fixed point: it lies within
`105/10²¹` (in `ℓ¹`) of the explicit rational coefficient list `fbL`.  Everything that ball
arithmetic proves about the fixed point starts from this bound. -/
theorem lanford_hyperbolic_ball :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (φ : X →L[ℝ] ℝ) (δ : ℝ),
      ‖f - ev fbL‖ ≤ 105 / 10 ^ 21 ∧
      T f = f ∧
      (AnalyticOnNhd ℝ (G f) (Icc (-1) 1) ∧ (∀ x, G f (-x) = G f x) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f x ∈ Icc (-1 : ℝ) 1) ∧ G f 0 = 1 ∧ G f 1 = -(lam f) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f (G f (lam f * x)) = -(lam f) * G f x)) ∧
      |lam f - 399535280523134489858 / 10 ^ 21| ≤ 11 / 10 ^ 20 ∧
      (StrictAntiOn (G f) (Icc 0 1) ∧ deriv (deriv (G f)) 0 ≤ -8 / 5 ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, G f x ≤ 1 - 4 / 5 * x ^ 2) ∧
      (∀ᶠ h in 𝓝 f, 39 / 100 ≤ lam h ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
        G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x))) ∧
      HasFDerivAt T L f ∧
      (∀ x, EL (L x) = (lam f)⁻¹ ^ 2 * EL x) ∧
      (v ≠ 0 ∧ L v = δ • v ∧ EL v = 0 ∧ |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13) ∧
      (φ v = 1 ∧ ∀ x, φ (L x) = δ * φ x) ∧
      (∀ x, EL x = 0 → φ x = 0 → ∀ n : ℕ,
        ‖(L ^ n) x‖ ≤ 3 * 10 ^ 8 * (4 / 25) ^ n * ‖x‖) ∧
      ∃ r₁ : ℝ, 0 < r₁ ∧
        (∀ s ≤ r₁, ∀ g₁ g₂ : X, ‖g₁ - f‖ ≤ s → ‖g₂ - f‖ ≤ s →
          ‖T g₁ - T g₂ - L (g₁ - g₂)‖ ≤ 10 ^ 6 * s * ‖g₁ - g₂‖) ∧
        (∀ g : X, ‖g - f‖ ≤ r₁ → DifferentiableAt ℝ T g) ∧
        ∀ g : X, ‖g - f‖ ≤ r₁ → EL g = 1 → EL (T g) = 1 := by
  obtain ⟨hH, hqm, -, -, -⟩ := cert_stage
  obtain ⟨hHr, f, hf, hT⟩ := cert_fixed
  have hr0 : (0 : ℝ) ≤ ((105 / 10 ^ 21 : ℚ) : ℝ) := hHr.r0
  have hrR : ((105 / 10 ^ 21 : ℚ) : ℝ) < ((106 / 10 ^ 21 : ℚ) : ℝ) := castLt (by decide +kernel)
  have hfR : ‖f - ev fbL‖ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) := hf.trans hrR.le
  have hsf : ‖sig (lam f)‖ ≤ 1 := (hH.norm_sig hfR).trans (by norm_num)
  have hqf : ‖qOf f‖ ≤ 1 := (hH.norm_qOf hfR).trans (by norm_num)
  have hqq : ‖qOf (ev fbL)‖ + 244 / 5 * ((105 / 10 ^ 21 : ℚ) : ℝ) ≤ 694 / 1000 := by
    have h1 := hqm.norm_le
    have h2 : bNorm qBlit + 244 / 5 * (105 / 10 ^ 21) ≤ 694 / 1000 := by decide +kernel
    have h3 := castLe h2
    push_cast at h3 ⊢
    linarith
  have hpos : (0 : ℝ) < ((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ) := by linarith
  have hf' : Hyp f (((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ)) :=
    hH.shift hf hr0 hpos.le (by linarith) hqq
  have hD := hasFDerivAt_T hf' hpos hsf hqf
  -- the neighbourhood statements
  obtain ⟨r₁, hr₁def⟩ : ∃ r₁ : ℝ, r₁ = 5 / 10 ^ 22 := ⟨_, rfl⟩
  have hr₁pos : 0 < r₁ := by rw [hr₁def]; norm_num
  have hr₁le : r₁ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ) := by
    rw [hr₁def]; push_cast; norm_num
  have hnear : ∀ s ≤ r₁, ∀ g₁ g₂ : X, ‖g₁ - f‖ ≤ s → ‖g₂ - f‖ ≤ s →
      ‖T g₁ - T g₂ - LL f hsf hqf (g₁ - g₂)‖ ≤ 10 ^ 6 * s * ‖g₁ - g₂‖ := by
    intro s hs g₁ g₂ h1 h2
    have hs0 : 0 ≤ s := (norm_nonneg _).trans h1
    have hfs : Hyp f s :=
      ⟨hs0, by linarith [hf'.r1], by linarith [hf'.F], by linarith [hf'.l1],
        by linarith [hf'.l2], hf'.q⟩
    rw [LL_apply]
    exact T_nearLin hfs h1 h2
  have hdiff : ∀ g : X, ‖g - f‖ ≤ r₁ → DifferentiableAt ℝ T g := by
    intro g hg
    have hgb : ‖g - ev fbL‖ ≤ ((1055 / 10 ^ 22 : ℚ) : ℝ) := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub g f (ev fbL)
      have e : ((1055 / 10 ^ 22 : ℚ) : ℝ) = r₁ + ((105 / 10 ^ 21 : ℚ) : ℝ) := by
        rw [hr₁def]; push_cast; norm_num
      rw [e]; linarith
    have hq2 : ‖qOf (ev fbL)‖ + 244 / 5 * ((1055 / 10 ^ 22 : ℚ) : ℝ) ≤ 694 / 1000 := by
      have h1 := hqm.norm_le
      have h2 : bNorm qBlit + 244 / 5 * (1055 / 10 ^ 22) ≤ 694 / 1000 := by decide +kernel
      have h3 := castLe h2
      push_cast at h3 ⊢
      linarith
    have hg0 : (0 : ℝ) ≤ ((1055 / 10 ^ 22 : ℚ) : ℝ) := (norm_nonneg _).trans hgb
    have hgH : Hyp g r₁ :=
      hH.shift hgb hg0 hr₁pos.le (by rw [hr₁def]; push_cast; norm_num) hq2
    have hgR : ‖g - ev fbL‖ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) :=
      hgb.trans (by push_cast; norm_num)
    exact (hasFDerivAt_T hgH hr₁pos ((hH.norm_sig hgR).trans (by norm_num))
      ((hH.norm_qOf hgR).trans (by norm_num))).differentiableAt
  have hinv : ∀ g : X, ‖g - f‖ ≤ r₁ → EL g = 1 → EL (T g) = 1 := by
    intro g hg h0
    have hg' : ‖g - f‖ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ) :=
      hg.trans hr₁le
    have h1 := T_spec (f := g) ((hf'.norm_sig hg').trans (by norm_num))
      ((hf'.norm_qOf hg').trans (by norm_num)) (x := 0) (by norm_num)
    have hl : lam g ≠ 0 := by linarith [hf'.lam_lo hg']
    rw [EL_apply] at h0 ⊢
    have e : G g 1 = -lam g := by rw [lam_eq_G]; ring
    rw [h1, mul_zero, h0, e]
    field_simp
  -- the function of the fixed point
  have hc0 : |pevQ fbL (-2 / 5) - 1| ≤ 1 / 100 := by decide +kernel
  have hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ 96 / 100 := by
    decide +kernel
  have hup : fbL.getD 1 0 + 96 / 100 + 1 / 10 ^ 5 ≤ -2 := by decide +kernel
  have hfun := fixed_point_function hHr hf hT hc0 (96 / 100) hE hup (by decide +kernel)
  have h01 : G f 0 = 1 := hfun.2.2.2.1
  have hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100 := by
    have h := castLe hc0
    push_cast at h
    rw [evl_ev abs_t0_le]
    have e1 := pev_cast fbL (-2 / 5)
    push_cast at e1
    rw [e1]
    exact h
  have hlam : |lam f - 399535280523134489858 / 10 ^ 21| ≤ 11 / 10 ^ 20 := by
    have ha := hHr.abs_lam hf
    rw [lam_ev] at ha
    have h2 : |lbQ fbL - 399535280523134489858 / 10 ^ 21| + 105 / 10 ^ 21 ≤ 11 / 10 ^ 20 := by
      decide +kernel
    have h3 := castLe h2
    push_cast at h3 ha
    have h4 := abs_sub_le (lam f) (lbQ fbL : ℝ) (399535280523134489858 / 10 ^ 21)
    linarith
  have hshape : StrictAntiOn (G f) (Icc 0 1) ∧ deriv (deriv (G f)) 0 ≤ -8 / 5 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, G f x ≤ 1 - 4 / 5 * x ^ 2 := by
    refine ⟨G_strictAntiOn hf hHr.r1 (96 / 100) hE hup,
      deriv_deriv_G_zero_le hf hHr.r1 (96 / 100) hE hup, fun x hx => ?_⟩
    have h := G_le_parabola hf hHr.r1 (96 / 100) hE hup hx
    rwa [h01] at h
  have hev : ∀ᶠ h in 𝓝 f, 39 / 100 ≤ lam h ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x)) := by
    filter_upwards [Metric.closedBall_mem_nhds f hpos] with h hh
    have hh' : ‖h - f‖ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ) := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hh
    refine ⟨hf'.lam_lo hh', fun x hx => ?_⟩
    exact T_spec ((hf'.norm_sig hh').trans (by norm_num))
      ((hf'.norm_qOf hh').trans (by norm_num)) (by nlinarith [hx.1, hx.2])
  -- the eigenpair
  obtain ⟨y, hy, hLv⟩ := cert_eigen_strong hf
  obtain ⟨v, hvdef⟩ : ∃ v : X, v = ev vL + zcL 2 y := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (deltaHat : ℝ) + y 2 := ⟨_, rfl⟩
  rw [← hvdef, ← hδdef, ← LL_apply f hsf hqf] at hLv
  have hyn : ‖y‖ ≤ 2406 / 10 ^ 15 := by
    refine hy.trans (le_of_eq ?_)
    push_cast
    norm_num
  have hδ : |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13 := by
    have h1 : |δ - (deltaHat : ℝ)| ≤ 2406 / 10 ^ 15 := by
      rw [hδdef, add_sub_cancel_left]
      exact (abs_apply_le y 2).trans hyn
    have h2 : |deltaHat - 4669201609103 / 10 ^ 12| + 2406 / 10 ^ 15 ≤ 25 / 10 ^ 13 := by
      decide +kernel
    have h3 := castLe h2
    push_cast at h3
    have h4 := abs_sub_le δ (deltaHat : ℝ) (4669201609103 / 10 ^ 12)
    linarith
  have hvL2 : vL.getD 2 0 = 1 := by decide +kernel
  have hv2 : v 2 = 1 := by
    have h1 : (ev vL + zcL 2 y) 2 = (ev vL) 2 + (zcL 2 y) 2 := rfl
    rw [hvdef, h1, zcL_apply_self, ev_apply, hvL2]
    simp
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0] at hv2
    have : (0 : X) 2 = 0 := rfl
    rw [this] at hv2
    exact zero_ne_one hv2
  have hvclose : ‖v - ev vL‖ ≤ ((4812 / 10 ^ 15 : ℚ) : ℝ) := by
    rw [hvdef, add_sub_cancel_left]
    refine (norm_zcL_le 2 y).trans ?_
    push_cast
    linarith
  -- the normalisation direction
  have hEL : ∀ x, EL (LL f hsf hqf x) = (lam f)⁻¹ ^ 2 * EL x := by
    intro x
    rw [LL_apply]
    exact EL_Lfun_fixed hHr hf hT hc (96 / 100) hE hup x
  have hl1 := hHr.lam_lo hf
  have hl2 := hHr.lam_hi hf
  have hlpos : 0 < lam f := by linarith
  have hμ : 25 / 4 ≤ (lam f)⁻¹ ^ 2 := by
    have h1 : 5 / 2 ≤ (lam f)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hlpos]
      norm_num
      linarith
    nlinarith
  have hδhi : δ ≤ 467 / 100 := by
    have := (abs_le.mp hδ).2
    linarith
  have hδlo : 466 / 100 ≤ δ := by
    have := (abs_le.mp hδ).1
    linarith
  have hδμ : δ ≠ (lam f)⁻¹ ^ 2 := by
    intro h
    rw [h] at hδhi
    linarith
  have hEv : EL v = 0 := by
    have h := hEL v
    rw [hLv, map_smul, smul_eq_mul] at h
    have h2 : (δ - (lam f)⁻¹ ^ 2) * EL v = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hδμ)
  -- hyperbolicity
  obtain ⟨hDn, hψb, hLb, hVn⟩ := cert_decay hf hvclose hsf hqf
  have hψv : psiL 2 ((vL.getD 2 0 : ℚ) : ℝ) v = 1 := by
    rw [psiL_apply, hv2, hvL2]
    simp
  have hρ0 : (0 : ℝ) ≤ ((4 / 25 : ℚ) : ℝ) := by push_cast; norm_num
  have hρδ : ((4 / 25 : ℚ) : ℝ) < δ := by push_cast; linarith
  obtain ⟨φ, hφv, hφL, hW⟩ := hyperbolic_splitting (LL f hsf hqf) EL
    (psiL 2 ((vL.getD 2 0 : ℚ) : ℝ)) 1 v hLv hEL hEv EL_one hψv hδμ hρ0 hρδ
    (by push_cast; norm_num) hDn hψb (by push_cast; norm_num) hLb (by push_cast; norm_num) hVn
  have hVnum : ((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ) ≤ 264 / 100 := by
    have h2 : norm1 vL + 4812 / 10 ^ 15 ≤ 264 / 100 := by decide +kernel
    have h3 := castLe h2
    push_cast at h3 ⊢
    exact h3
  have hV0 : (0 : ℝ) ≤ ((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ) :=
    (norm_nonneg v).trans hVn
  have hK : (1 + ((1 : ℚ) : ℝ) * (((111 / 5 : ℚ) : ℝ) + ((22 / 10 ^ 14 : ℚ) : ℝ))
        * (((5 : ℚ) : ℝ) * ((432 : ℚ) : ℝ)) / (δ - ((4 / 25 : ℚ) : ℝ))
        * (((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ)))
      * (((5 : ℚ) : ℝ) * ((432 : ℚ) : ℝ))
      * (1 + ((1 : ℚ) : ℝ) * (((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ)))
      ≤ 3 * 10 ^ 8 := by
    obtain ⟨Vn, hVndef⟩ : ∃ Vn : ℝ,
        Vn = ((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ) := ⟨_, rfl⟩
    rw [← hVndef] at hVnum hV0 ⊢
    push_cast
    have hden : (9 / 2 : ℝ) ≤ δ - 4 / 25 := by linarith
    have hq : 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) ≤ (10657 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hq0 : (0 : ℝ) ≤ 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) :=
      div_nonneg (by norm_num) (by linarith)
    have h1 : 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) * Vn
        ≤ 10657 * (264 / 100) := mul_le_mul hq hVnum hV0 (by norm_num)
    have h2 : (0 : ℝ) ≤ 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) * Vn :=
      mul_nonneg hq0 hV0
    have h3 : (1 + 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) * Vn) * (5 * 432)
        ≤ (1 + 10657 * (264 / 100)) * (5 * 432) := by nlinarith
    have h4 : (0 : ℝ) ≤ (1 + 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) * Vn)
        * (5 * 432) := by positivity
    have h5 : (1 + 1 * (111 / 5 + 22 / 10 ^ 14) * (5 * 432) / (δ - 4 / 25) * Vn) * (5 * 432)
          * (1 + 1 * Vn)
        ≤ (1 + 10657 * (264 / 100)) * (5 * 432) * (1 + 1 * (264 / 100)) :=
      mul_le_mul h3 (by linarith) (by linarith) (by norm_num)
    refine h5.trans ?_
    norm_num
  have hball : ‖f - ev fbL‖ ≤ 105 / 10 ^ 21 := by
    have h := hf
    push_cast at h
    exact h
  refine ⟨f, LL f hsf hqf, v, φ, δ, hball, hT, hfun, hlam, hshape, hev, hD, hEL,
    ⟨hvne, hLv, hEv, hδ⟩, ⟨hφv, hφL⟩, fun x hEx hφx n => ?_,
    ⟨r₁, hr₁pos, hnear, hdiff, hinv⟩⟩
  refine (hW x hEx hφx n).trans ?_
  have e : (((4 / 25 : ℚ) : ℝ)) = 4 / 25 := by push_cast; norm_num
  rw [e] at hK ⊢
  have hpw : (0 : ℝ) ≤ (4 / 25 : ℝ) ^ n * ‖x‖ := by positivity
  have := mul_le_mul_of_nonneg_right hK hpw
  linarith

/-- `lanford_hyperbolic` together with three statements on a ball round the fixed point: the
nonlinearity `T - L` has Lipschitz constant `10⁶ s` on the ball of radius `s` (so `T` is
`C^{1,1}`-close to `L` there), `T` is differentiable at every point of the ball, and `T`
preserves the normalisation `G g 0 = 1` there. -/
theorem lanford_hyperbolic_nbhd :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (φ : X →L[ℝ] ℝ) (δ : ℝ),
      T f = f ∧
      (AnalyticOnNhd ℝ (G f) (Icc (-1) 1) ∧ (∀ x, G f (-x) = G f x) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f x ∈ Icc (-1 : ℝ) 1) ∧ G f 0 = 1 ∧ G f 1 = -(lam f) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f (G f (lam f * x)) = -(lam f) * G f x)) ∧
      |lam f - 399535280523134489858 / 10 ^ 21| ≤ 11 / 10 ^ 20 ∧
      (StrictAntiOn (G f) (Icc 0 1) ∧ deriv (deriv (G f)) 0 ≤ -8 / 5 ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, G f x ≤ 1 - 4 / 5 * x ^ 2) ∧
      (∀ᶠ h in 𝓝 f, 39 / 100 ≤ lam h ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
        G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x))) ∧
      HasFDerivAt T L f ∧
      (∀ x, EL (L x) = (lam f)⁻¹ ^ 2 * EL x) ∧
      (v ≠ 0 ∧ L v = δ • v ∧ EL v = 0 ∧ |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13) ∧
      (φ v = 1 ∧ ∀ x, φ (L x) = δ * φ x) ∧
      (∀ x, EL x = 0 → φ x = 0 → ∀ n : ℕ,
        ‖(L ^ n) x‖ ≤ 3 * 10 ^ 8 * (4 / 25) ^ n * ‖x‖) ∧
      ∃ r₁ : ℝ, 0 < r₁ ∧
        (∀ s ≤ r₁, ∀ g₁ g₂ : X, ‖g₁ - f‖ ≤ s → ‖g₂ - f‖ ≤ s →
          ‖T g₁ - T g₂ - L (g₁ - g₂)‖ ≤ 10 ^ 6 * s * ‖g₁ - g₂‖) ∧
        (∀ g : X, ‖g - f‖ ≤ r₁ → DifferentiableAt ℝ T g) ∧
        ∀ g : X, ‖g - f‖ ≤ r₁ → EL g = 1 → EL (T g) = 1 := by
  obtain ⟨f, L, v, φ, δ, -, h⟩ := lanford_hyperbolic_ball
  exact ⟨f, L, v, φ, δ, h⟩

/-- **Lanford's theorem with hyperbolicity**, in the project's vocabulary.  `f` is the fixed
point, `L` the derivative of `T` at `f`, `v` the `δ`-eigenvector, `φ` the left eigenfunctional;
`EL x = G x 0` is the value at `0`, and `lam f = -G f 1 = 1/α`. -/
theorem lanford_hyperbolic :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (φ : X →L[ℝ] ℝ) (δ : ℝ),
      T f = f ∧
      (AnalyticOnNhd ℝ (G f) (Icc (-1) 1) ∧ (∀ x, G f (-x) = G f x) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f x ∈ Icc (-1 : ℝ) 1) ∧ G f 0 = 1 ∧ G f 1 = -(lam f) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, G f (G f (lam f * x)) = -(lam f) * G f x)) ∧
      |lam f - 399535280523134489858 / 10 ^ 21| ≤ 11 / 10 ^ 20 ∧
      (StrictAntiOn (G f) (Icc 0 1) ∧ deriv (deriv (G f)) 0 ≤ -8 / 5 ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, G f x ≤ 1 - 4 / 5 * x ^ 2) ∧
      (∀ᶠ h in 𝓝 f, 39 / 100 ≤ lam h ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
        G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x))) ∧
      HasFDerivAt T L f ∧
      (∀ x, EL (L x) = (lam f)⁻¹ ^ 2 * EL x) ∧
      (v ≠ 0 ∧ L v = δ • v ∧ EL v = 0 ∧ |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13) ∧
      (φ v = 1 ∧ ∀ x, φ (L x) = δ * φ x) ∧
      ∀ x, EL x = 0 → φ x = 0 → ∀ n : ℕ,
        ‖(L ^ n) x‖ ≤ 3 * 10 ^ 8 * (4 / 25) ^ n * ‖x‖ := by
  obtain ⟨f, L, v, φ, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := lanford_hyperbolic_nbhd
  exact ⟨f, L, v, φ, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- `lanford_theorem_nbhd` together with the place of the fixed point (within `105/10²¹` of
`ev fbL`). -/
theorem lanford_theorem_ball :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (φ : X →L[ℝ] ℝ) (δ : ℝ),
      ‖f - ev fbL‖ ≤ 105 / 10 ^ 21 ∧
      Lanford.IsLanfordFixedPoint T f L v φ (lam f)⁻¹ δ ∧
      ∃ r₁ : ℝ, 0 < r₁ ∧
        (∀ s ≤ r₁, ∀ g₁ g₂ : X, ‖g₁ - f‖ ≤ s → ‖g₂ - f‖ ≤ s →
          ‖T g₁ - T g₂ - L (g₁ - g₂)‖ ≤ 10 ^ 6 * s * ‖g₁ - g₂‖) ∧
        (∀ g : X, ‖g - f‖ ≤ r₁ → DifferentiableAt ℝ T g) ∧
        ∀ g : X, ‖g - f‖ ≤ r₁ → EL g = 1 → EL (T g) = 1 := by
  obtain ⟨f, L, v, φ, δ, hball, hT, ⟨g1, g2, g3, g4, g5, g6⟩, hlam, ⟨s1, s2, s3⟩, hev, hD,
    hEL, ⟨hvne, hLv, hEv, hδ⟩, ⟨hφv, hφL⟩, hW, hnb⟩ := lanford_hyperbolic_ball
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlam
  have hlpos : 0 < lam f := by linarith
  have hδhi : δ ≤ 467 / 100 := by have := (abs_le.mp hδ).2; linarith
  have hδlo : 466 / 100 ≤ δ := by have := (abs_le.mp hδ).1; linarith
  have hμ : 25 / 4 ≤ (lam f)⁻¹ ^ 2 := by
    have h1 : 5 / 2 ≤ (lam f)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hlpos]
      norm_num
      linarith
    nlinarith
  have hδμ : δ ≠ (lam f)⁻¹ ^ 2 := by
    intro h
    rw [h] at hδhi
    linarith
  have hρ0 : (0 : ℝ) ≤ 4 / 25 := by norm_num
  have hρδ : (4 / 25 : ℝ) < δ := by linarith
  refine ⟨f, L, v, φ, δ, hball, ?_, hnb⟩
  refine
    { faithful := fun a b h => G_injective h
      doubling := ?_
      fixed := hT
      analytic := g1
      even := g2
      maps_to := g3
      normalised := g4
      alpha_eq := by rw [scale_eq_lam]
      alpha_enclosure := ?_
      functional_equation := ?_
      strictAnti := s1
      quadratic_max := lt_of_le_of_lt s2 (by norm_num)
      below_parabola := s3
      differentiable := hD
      normalisation_invariant := ?_
      normalisation_direction := fun x => by
        have h := hEL x
        rwa [EL_apply, EL_apply] at h
      eigenvector_ne := hvne
      eigenvector_tangent := by
        have h := hEv
        rwa [EL_apply] at h
      eigen := hLv
      delta_enclosure := hδ
      eigenfunction_analytic := analyticOnNhd_G v
      eigenfunction_even := G_even v
      eigenfunction_ne := ?_
      dual_eigen := hφL
      dual_normalised := hφv
      contraction := fun x hx hφx n => hW x (by rw [EL_apply]; exact hx) hφx n
      simple := fun m x hx =>
        gen_eigenspace_eq_span L EL φ v hLv hEL hEv hφv hφL hδμ hρ0 hρδ hW m x hx
      eigenvalues := ?_ }
  · rw [scale_eq_lam]
    filter_upwards [hev] with h hh
    exact hh.2
  · rw [abs_le]
    constructor
    · have h : (2502907875095892822 / 10 ^ 18 - 1 / 10 ^ 18 : ℝ) ≤ (lam f)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hlpos]
        norm_num
        linarith
      linarith
    · have h : (lam f)⁻¹ ≤ (2502907875095892822 / 10 ^ 18 + 1 / 10 ^ 18 : ℝ) := by
        rw [inv_le_comm₀ hlpos (by norm_num)]
        norm_num
        linarith
      linarith
  · intro x hx
    have h := g6 x hx
    have e1 : x / (lam f)⁻¹ = lam f * x := by field_simp
    change G f x = -(lam f)⁻¹ * G f (G f (x / (lam f)⁻¹))
    rw [e1, h]
    field_simp
  · filter_upwards [hev] with h hh h0
    have h1 := hh.2 0 ⟨by norm_num, by norm_num⟩
    have hl : lam h ≠ 0 := by linarith [hh.1]
    change G (T h) 0 = 1
    have h0' : G h 0 = 1 := h0
    have e : G h 1 = -lam h := by rw [lam_eq_G]; ring
    rw [h1, mul_zero, h0', e]
    field_simp
  · by_contra hall
    refine hvne (G_injective fun x hx => ?_)
    rw [G_zero_vec]
    by_contra hne
    exact hall ⟨x, hx, hne⟩
  · intro z x y hxy hLx hLy
    by_cases hz : ‖z‖ ≤ 4 / 25
    · exact Or.inr (Or.inr hz)
    · rcases complex_eigenvalue_cases L EL φ hEL hφL hρ0 hW hxy hLx hLy (not_le.mp hz)
        with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- `lanford_theorem` with the witnesses of `lanford_hyperbolic_nbhd` and its statements on a
ball round the fixed point (`T` is the project's doubling operator). -/
theorem lanford_theorem_nbhd :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (φ : X →L[ℝ] ℝ) (δ : ℝ),
      Lanford.IsLanfordFixedPoint T f L v φ (lam f)⁻¹ δ ∧
      ∃ r₁ : ℝ, 0 < r₁ ∧
        (∀ s ≤ r₁, ∀ g₁ g₂ : X, ‖g₁ - f‖ ≤ s → ‖g₂ - f‖ ≤ s →
          ‖T g₁ - T g₂ - L (g₁ - g₂)‖ ≤ 10 ^ 6 * s * ‖g₁ - g₂‖) ∧
        (∀ g : X, ‖g - f‖ ≤ r₁ → DifferentiableAt ℝ T g) ∧
        ∀ g : X, ‖g - f‖ ≤ r₁ → EL g = 1 → EL (T g) = 1 := by
  obtain ⟨f, L, v, φ, δ, -, h⟩ := lanford_theorem_ball
  exact ⟨f, L, v, φ, δ, h⟩

/-- **Lanford's theorem.**  The statement of `Feigenbaum/FeigenbaumLanfordStatement.lean`: the
period-doubling operator has a fixed point with Feigenbaum's `α`; it is unimodal with a
nondegenerate maximum; the derivative has the eigenvalue `δ`, which is simple; and apart from
`δ` the linearised operator on the normalised tangent space contracts at the rate `4/25`. -/
theorem lanford_theorem : Lanford.LanfordTheorem := by
  obtain ⟨f, L, v, φ, δ, h, -⟩ := lanford_theorem_nbhd
  exact ⟨T, f, L, v, φ, _, δ, h⟩

end Feigenbaum
