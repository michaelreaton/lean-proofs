module

public import MertensDisproof.MertensLocatedBoundMain
public import MertensDisproof.MertensLocatedBoundCert
public import MertensDisproof.MertensLocatedBoundStatement

@[expose] public section

/-!
# The Mertens conjecture fails below `exp(10^238)`

`mertens_counterexample_below`: some real `x` with `1 ≤ x ≤ exp(10^238)` has `|M(x)| > √x`;
`least_mertens_violation_below`: the least integer `n₀` with `M(n₀)² > n₀` exists and is at most
`exp(10^238)`.  No hypotheses; the three standard axioms only.

This bound is far weaker than the literature: Kim and Nguyen (2024/25) give
`exp(1.96 × 10^19)`, and Pintz (1987) gave `exp(3.21 × 10^64)`.

Ingredients, all from the existing kernel-checked certificate (`MertensCert`, unchanged) plus
three new boolean checks (`MertensLocatedBoundCert`):

* the 500 certified zeros give `Re Σ tri(γ) res(γ) e^{iγY} > 1.09` at `Y ≈ 1.52 × 10^192`
  with Fejér cutoff `T = 51967/64`;
* the coarse cells give `|ζ| ≥ 1/(D·2^32) - 56000 δ` or `|ζ(s)| ≥ |s - ρ| / D` in the strip
  `|Re s - 1/2| ≤ δ = 10^-60`, `|Im s| ≤ T`, where `D ≈ 1.33 × 10^36`
  (`MertensLocatedBoundZeta`), hence `|res| ≤ 2D`;
* the spectral mean on `Re s = 1/2 + a`, `a = 10^-234`, is at least `1.09 - 0.011`
  (`MertensLocatedBoundPoles`, `MertensLocatedBoundContour`);
* the stopped Fejér criterion (`MertensLocatedBoundStopped`) then forces a violation below
  `exp(U)` as soon as the gain `exp(-a U / 2)`, with `a U / 2 = 5000`, beats the product of the
  interpolation factor `(5U + 1)^(1 - a)` and the local bound `8 (T + 2)^3 D / a ≈ 5.7 × 10^279`
  on the normalised inverse `(s + 1)^3 / (s ζ₁(s))`, where `ζ₁(s) = (s - 1) ζ(s)`.
-/

namespace MertensDisproof.MertensLocatedBound

open Complex MertensDisproof MertensDisproof.Cert

theorem margin_sound {g : FG} {p : FP} {γ : ℝ} (hm : marginChk g p = true)
    (hp : FineOK g p γ) (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hTTd : 0 < g.TTd) :
    1 / 2 ≤ γ ∧ γ ≤ (g.TTn : ℝ) / g.TTd - 1 / 2 := by
  unfold marginChk at hm
  obtain ⟨h1, h2⟩ := of_decide_eq_true hm
  have h1r : (g.Td : ℝ) * g.Dl + 2 * g.Td ≤ 2 * p.Tn * g.Dl := by exact_mod_cast h1
  have h2r : 2 * ((p.Tn : ℝ) * g.Dl + g.Td) * g.TTd + g.TTd * g.Td * g.Dl ≤
      2 * g.TTn * g.Td * g.Dl := by exact_mod_cast h2
  have hTdr : (0 : ℝ) < g.Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < g.Dl := by exact_mod_cast hDl
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hγ := abs_le.mp hp.1
  have k1 : 1 / 2 + 1 / (g.Dl : ℝ) ≤ (p.Tn : ℝ) / g.Td := by
    rw [le_div_iff₀ hTdr]
    have e : (1 / 2 + 1 / (g.Dl : ℝ)) * g.Td = ((g.Td : ℝ) * g.Dl + 2 * g.Td) / (2 * g.Dl) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  have k2 : (p.Tn : ℝ) / g.Td + 1 / (g.Dl : ℝ) + 1 / 2 ≤ (g.TTn : ℝ) / g.TTd := by
    rw [le_div_iff₀ hTTdr]
    have e : ((p.Tn : ℝ) / g.Td + 1 / (g.Dl : ℝ) + 1 / 2) * g.TTd =
        (2 * ((p.Tn : ℝ) * g.Dl + g.Td) * g.TTd + g.TTd * g.Td * g.Dl) / (2 * g.Td * g.Dl) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  constructor <;> linarith [hγ.1, hγ.2]

theorem zset_symm {gs : List ℝ} {γ : ℝ} (h : γ ∈ zset gs) : -γ ∈ zset gs := by
  rcases mem_zset.mp h with h | h
  · exact mem_zset.mpr (Or.inr (by rwa [neg_neg]))
  · exact mem_zset.mpr (Or.inl h)

theorem card_zset_le (gs : List ℝ) : (zset gs).card ≤ 2 * gs.length := by
  classical
  have h1 : (zset gs).card ≤
      gs.toFinset.card + (gs.toFinset.image (fun x : ℝ => -x)).card := by
    unfold zset; exact Finset.card_union_le _ _
  have h2 : (gs.toFinset.image (fun x : ℝ => -x)).card ≤ gs.toFinset.card :=
    Finset.card_image_le
  have h3 : gs.toFinset.card ≤ gs.length := List.toFinset_card_le gs
  omega

/-- The numerical heart of the bound, with every quantity explicit.  (The large constants
are named variables with defining equations: Lean unfolds literal powers such as `10 ^ 234`
when it inspects strict real inequalities.) -/
theorem numeric_main {S T a δ' Y U K R m0 P : ℝ} (hT : T = 51967 / 64) (ha : a = 1 / 10 ^ 234)
    (hδ : δ' = 1 / 10 ^ 60) (hU : U = 10 ^ 238) (hK : K = 1329227995784915884304521879603543061)
    (hR : R = 2000 * K) (hm : m0 = 1 / (K * 2 ^ 32) - 56000 * (1 / 10 ^ 60))
    (hP : P = 10 ^ 192) (hS : 109 / 100 < S) (hY1 : P ≤ Y) (hY2 : Y ≤ 2 * P) :
    1 + T / Real.pi * (((5 * U + 1) ^ (1 - a) * (10 * Real.exp (-(U / 2))) ^ a) *
        (8 * (T + 2) ^ 3 * K / a)) <
      S - R * (2 * a * Y + 6 / (Real.pi * T * Y)) -
        1 / Real.pi * (3 * T * Real.exp (-((a + δ') * Y)) * ((4 * K + R) / δ') +
          6 * (a + δ') * (4 / m0 + 2 * R)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((6 : ℝ) ^ 250) ^ 4 := ⟨_, rfl⟩
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hT0 : 0 < T := by rw [hT]; norm_num
  have ha0 : 0 < a := by rw [ha]; norm_num
  have ha1 : a ≤ 1 := by rw [ha]; norm_num
  have hδ0 : 0 < δ' := by rw [hδ]; norm_num
  have hK0 : 0 < K := by rw [hK]; norm_num
  have hR0 : 0 < R := by rw [hR]; positivity
  have hm0 : 0 < m0 := by rw [hm, hK]; norm_num
  have hP0 : 0 < P := by rw [hP]; positivity
  have hE0 : 0 < E := by rw [hE]; positivity
  have hY0 : 0 < Y := lt_of_lt_of_le hP0 hY1
  -- the stopped-criterion term
  have hA : (5 * U + 1) ^ (1 - a) ≤ 5 * U + 1 := by
    have h1 : (1 : ℝ) ≤ 5 * U + 1 := by rw [hU]; norm_num
    calc (5 * U + 1) ^ (1 - a) ≤ (5 * U + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 5 * U + 1 := Real.rpow_one _
  have he : E ≤ Real.exp 5000 := by
    have h5 : (6 : ℝ) ≤ Real.exp 5 := by have := Real.add_one_le_exp (5 : ℝ); linarith
    rw [hE]
    calc ((6 : ℝ) ^ 250) ^ 4 = (6 : ℝ) ^ 1000 := by rw [← pow_mul]
      _ ≤ (Real.exp 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h5 1000
      _ = Real.exp 5000 := by rw [← Real.exp_nat_mul]; norm_num
  have hB : (10 * Real.exp (-(U / 2))) ^ a ≤ 10 / E := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    have h1 : (10 : ℝ) ^ a ≤ 10 := by
      calc (10 : ℝ) ^ a ≤ (10 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
        _ = 10 := Real.rpow_one _
    have h2 : -(U / 2) * a = -5000 := by rw [hU, ha]; norm_num
    rw [h2, Real.exp_neg]
    have h3 : (Real.exp 5000)⁻¹ ≤ 1 / E := by
      rw [one_div]; exact inv_anti₀ hE0 he
    calc (10 : ℝ) ^ a * (Real.exp 5000)⁻¹ ≤ 10 * (1 / E) :=
          mul_le_mul h1 h3 (by positivity) (by norm_num)
      _ = 10 / E := by ring
  have hL0 : 0 ≤ 8 * (T + 2) ^ 3 * K / a := by positivity
  have hLHS : T / Real.pi * (((5 * U + 1) ^ (1 - a) * (10 * Real.exp (-(U / 2))) ^ a) *
        (8 * (T + 2) ^ 3 * K / a)) ≤
      T / 3 * (((5 * U + 1) * (10 / E)) * (8 * (T + 2) ^ 3 * K / a)) := by
    apply mul_le_mul (div_le_div_of_nonneg_left hT0.le (by norm_num) hpi.le) _ (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity) (by positivity)) hL0
  -- the pole term
  have hE1 : 2 * a * Y + 6 / (Real.pi * T * Y) ≤ 2 * a * (2 * P) + 6 / (3 * T * P) := by
    have i1 : 2 * a * Y ≤ 2 * a * (2 * P) := mul_le_mul_of_nonneg_left hY2 (by positivity)
    have i2 : 3 * T * P ≤ Real.pi * T * Y :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi.le hT0.le) hY1 hP0.le (by positivity)
    have i3 : 6 / (Real.pi * T * Y) ≤ 6 / (3 * T * P) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) i2
    linarith
  -- the regular part
  have hD : Real.exp (-((a + δ') * Y)) ≤ 1 / ((a + δ') * P) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have := Real.add_one_le_exp ((a + δ') * Y)
    have : (a + δ') * P ≤ (a + δ') * Y := mul_le_mul_of_nonneg_left hY1 (by positivity)
    linarith
  have hE2 : 1 / Real.pi * (3 * T * Real.exp (-((a + δ') * Y)) * ((4 * K + R) / δ') +
        6 * (a + δ') * (4 / m0 + 2 * R)) ≤
      1 / 3 * (3 * T * (1 / ((a + δ') * P)) * ((4 * K + R) / δ') +
        6 * (a + δ') * (4 / m0 + 2 * R)) := by
    have i1 : 3 * T * Real.exp (-((a + δ') * Y)) * ((4 * K + R) / δ') ≤
        3 * T * (1 / ((a + δ') * P)) * ((4 * K + R) / δ') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)
    apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le) (by linarith)
      (by positivity) (by norm_num)
  have hRE := mul_le_mul_of_nonneg_left hE1 hR0.le
  -- the explicit numbers
  have hnum : 1 + T / 3 * (((5 * U + 1) * (10 / E)) * (8 * (T + 2) ^ 3 * K / a)) <
      109 / 100 - R * (2 * a * (2 * P) + 6 / (3 * T * P)) -
        1 / 3 * (3 * T * (1 / ((a + δ') * P)) * ((4 * K + R) / δ') +
          6 * (a + δ') * (4 / m0 + 2 * R)) := by
    rw [hm, hR, hT, ha, hδ, hU, hK, hP, hE]
    norm_num
  linarith

theorem located_disproof :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ Real.exp (10 ^ 238) ∧ √x < |(MertensDisproof.mertens x : ℝ)| := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 10 ^ 238 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / 10 ^ 234 := ⟨_, rfl⟩
  obtain ⟨δ', hδ⟩ : ∃ δ' : ℝ, δ' = 1 / 10 ^ 60 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 10 ^ 192 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (cD : ℝ) := ⟨_, rfl⟩
  obtain ⟨m0, hm⟩ : ∃ m0 : ℝ, m0 = 1 / (K * 2 ^ 32) - 56000 * δ' := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2000 * K := ⟨_, rfl⟩
  rw [← hU]
  obtain ⟨gs, hgs, -, hTd, hDl, hTe, hS⟩ := cert_zeros
  obtain ⟨hTTn, hTTd, hYd, hY1, hY2, hcD⟩ := params_ok
  have hcl := logsChk_sound cLogs_ok
  have hcb := (bernChk_sound cBern_ok).1
  have hcbb := (bernChk_sound cBern_ok).2.2
  have hlink : ∀ c ∈ cells, linkChk fG.Td fG.Dl (fps.map FP.Tn) (shrinkHoles c) = true :=
    fun c hc => List.all_eq_true.mp shrunk_links_ok c hc
  have hgeo : ∀ c ∈ cells, geoChk c = true := fun c hc => List.all_eq_true.mp geo_ok c hc
  have hcD0 : 0 < cD := by rw [hcD]; norm_num
  have hTTd0 : 0 < fG.TTd := by rw [hTTd]; norm_num
  have hs1 : (-1, 16).1 < (0 : ℤ) := by norm_num
  have hs2 : 0 < ((-1 : ℤ), (16 : ℕ)).2 := by norm_num
  have hTv : (fG.TTn : ℝ) / fG.TTd = 51967 / 64 := by rw [hTTn, hTTd]; norm_num
  have hKv : K = 1329227995784915884304521879603543061 := by rw [hKdef, hcD]; norm_num
  have hYd' : (fG.Yd : ℝ) = 1024 := by rw [hYd]; norm_num
  have hYlo : P ≤ (fG.Yn : ℝ) / fG.Yd := by
    rw [hYd', le_div_iff₀ (by norm_num), hP]
    have : ((10 ^ 192 * 1024 : ℤ) : ℝ) ≤ (fG.Yn : ℝ) := by exact_mod_cast hY1
    push_cast at this; linarith
  have hYhi : (fG.Yn : ℝ) / fG.Yd ≤ 2 * P := by
    rw [hYd', div_le_iff₀ (by norm_num), hP]
    have : (fG.Yn : ℝ) ≤ ((2 * 10 ^ 192 * 1024 : ℤ) : ℝ) := by exact_mod_cast hY2
    push_cast at this; linarith
  have hlen : gs.length = 500 := by rw [← hgs.length_eq, fps_length]
  have hK0 : 0 < K := by rw [hKdef]; exact_mod_cast hcD0
  -- facts about the listed zeros
  have hmem : ∀ γ ∈ gs, ∃ p ∈ fps, FineOK fG p γ := forall₂_mem_right hgs
  have hmarg : ∀ γ ∈ gs, 1 / 2 ≤ γ ∧ γ ≤ (fG.TTn : ℝ) / fG.TTd - 1 / 2 := by
    intro γ hγ
    obtain ⟨p, hp, hpγ⟩ := hmem γ hγ
    exact margin_sound (List.all_eq_true.mp margins_ok p hp) hpγ hTd hDl hTTd0
  have hres1 : ∀ γ ∈ gs, ‖res γ‖ ≤ 2 * K := fun γ hγ => by
    rw [hKdef]
    exact norm_res_le_of_deriv (by exact_mod_cast hcD0) (deriv_zeta_lower hcl hcb hcbb cells_ok
      hlink hgeo hcD0 hTd hDl hs1 hs2 hgs hTe hγ)
  have hcases : ∀ γ ∈ zset gs, γ ∈ gs ∨ -γ ∈ gs := fun γ h => mem_zset.mp h
  refine located_generic (Q := zset gs) (T := (fG.TTn : ℝ) / fG.TTd) (a := a) (δ' := δ')
    (Y := (fG.Yn : ℝ) / fG.Yd) (U := U) (K := K) (R := R) (m0 := m0)
    (by rw [hTv]; norm_num) (by rw [ha]; norm_num) (by rw [hδ]; norm_num)
    (by rw [hTv, ha, hδ]; norm_num) (by rw [ha]; norm_num) (by rw [hδ]; norm_num)
    (lt_of_lt_of_le (by rw [hP]; norm_num) hYlo) (by rw [hU]; norm_num) hK0
    (by rw [hm, hKv, hδ]; norm_num) (by rw [ha, hm, hKv, hδ]; norm_num)
    (by rw [hm, hKv, hδ]; norm_num) (by rw [hm, hKv, hδ]; norm_num) (fun γ h => zset_symm h)
    ?_ ?_ ?_ ?_ ?_
    (numeric_main hTv ha hδ hU hKv hR (by rw [hm, hδ]) hP hS hYlo hYhi)
  · -- margins
    intro γ hγ
    rcases hcases γ hγ with h | h
    · obtain ⟨h1, h2⟩ := hmarg γ h
      rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hmarg (-γ) h
      rw [abs_of_neg (by linarith)]; exact ⟨h1, h2⟩
  · -- zeros
    intro γ hγ
    rcases hcases γ hγ with h | h
    · obtain ⟨p, -, hp⟩ := hmem γ h; exact hp.2.2.2.1
    · obtain ⟨p, -, hp⟩ := hmem (-γ) h
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, riemannZeta_conj, hp.2.2.2.1, map_zero]
  · -- simple
    intro γ hγ
    rcases hcases γ hγ with h | h
    · obtain ⟨p, -, hp⟩ := hmem γ h; exact hp.2.2.2.2.1
    · obtain ⟨p, -, hp⟩ := hmem (-γ) h
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, deriv_zeta_conj]
      intro h0
      exact hp.2.2.2.2.1 ((map_eq_zero _).mp h0)
  · -- the strip
    intro s h1 h2 h3
    have hre : |s.re - 1 / 2| ≤ δ' := by
      have : a ≤ δ' := by rw [ha, hδ]; norm_num
      rw [abs_le]; constructor <;> linarith
    have h := strip_lower hcl hcb hcbb cells_ok hlink hgeo hcD0 hTd hDl hs1 hs2 hgs hTe
      (by rw [hTv]; norm_num) (by rw [hδ]; norm_num) hre h3
    rwa [← hKdef, ← hm] at h
  · -- residues
    have hb : ∀ γ ∈ zset gs, ‖res γ‖ ≤ 2 * K := by
      intro γ hγ
      rcases hcases γ hγ with h | h
      · exact hres1 γ h
      · have e : res γ = (starRingEnd ℂ) (res (-γ)) := by rw [← res_neg, neg_neg]
        rw [e, Complex.norm_conj]; exact hres1 (-γ) h
    calc ∑ γ ∈ zset gs, ‖res γ‖ ≤ (zset gs).card • (2 * K) :=
          Finset.sum_le_card_nsmul _ _ _ hb
      _ = ((zset gs).card : ℝ) * (2 * K) := by rw [nsmul_eq_mul]
      _ ≤ 1000 * (2 * K) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_zset_le gs
          rw [hlen] at this
          exact_mod_cast this
      _ = R := by rw [hR]; ring

end MertensDisproof.MertensLocatedBound

namespace MertensDisproof.MertensLocated

open MertensDisproof.MertensLocatedBound

/-- **The Mertens conjecture fails below `exp(10^238)`.**  Some real `x` with
`1 ≤ x ≤ exp(10^238)` has `|M(x)| > √x`.  Far weaker than the literature (Kim and Nguyen
`exp(1.96 × 10^19)`; Pintz `exp(3.21 × 10^64)`), but kernel-checked with no hypotheses. -/
theorem mertens_counterexample_below : MertensCounterexampleBelow (10 ^ 238) := by
  obtain ⟨x, h1, h2, h3⟩ := located_disproof
  exact ⟨x, h1, h2, h3⟩

/-- An integer `n` with `1 ≤ n ≤ exp(10^238)` and `M(n)² > n`. -/
theorem mertens_nat_counterexample_below :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (10 ^ 238) ∧ IsMertensViolation n := by
  obtain ⟨x, hlo, hhi, hbad⟩ := mertens_counterexample_below
  let n := ⌊x⌋₊
  have hx : 0 ≤ x := zero_le_one.trans hlo
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have hM : mertens (n : ℝ) = mertens x := by simp [mertens, n]
  have hb : √(n : ℝ) < |(mertens n : ℝ)| :=
    (Real.sqrt_le_sqrt hn).trans_lt (by rwa [hM])
  have hsq : (√(n : ℝ)) ^ 2 < |(mertens n : ℝ)| ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
    exact hb
  rw [Real.sq_sqrt (Nat.cast_nonneg n), sq_abs] at hsq
  refine ⟨n, Nat.le_floor (by exact_mod_cast hlo), hn.trans hhi, ?_⟩
  unfold IsMertensViolation
  exact_mod_cast hsq

/-- **The least counterexample.**  The least integer `n₀` with `M(n₀)² > n₀` (equivalently
`|M(n₀)| > √n₀`) exists and is at most `exp(10^238)`. -/
theorem least_mertens_violation_below : LeastMertensViolationBelow (10 ^ 238) := by
  classical
  have hex : ∃ n : ℕ, IsMertensViolation n := by
    obtain ⟨n, -, -, h⟩ := mertens_nat_counterexample_below
    exact ⟨n, h⟩
  obtain ⟨n, -, hn, h⟩ := mertens_nat_counterexample_below
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm, ?_⟩
  exact (Nat.cast_le.mpr (Nat.find_min' hex h)).trans hn

end MertensDisproof.MertensLocated
