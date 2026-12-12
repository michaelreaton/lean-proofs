import Feigenbaum.FeigenbaumCert
import Feigenbaum.FeigenbaumEigen
import Feigenbaum.FeigenbaumNormal
import Feigenbaum.FeigenbaumEigData

/-!
# Lanford's theorem with Feigenbaum's constant `δ`

`T : X → X` is the period-doubling renormalisation operator written on Taylor coefficients:
`X = ℓ¹(ℕ, ℝ)`, a sequence `f` stands for the even function `G f x = ∑ f k ((2/5)(x² - 1))^k`,
and `G (T f) x = -(1/λ) G f (G f (λ x))` with `λ = lam f = -G f 1` (`T_spec`, `lam_eq_G`).

`lanford_feigenbaum`: `T` has a fixed point `f`; `G f` is the Feigenbaum function (analytic,
even, `G f 0 = 1`, maps `[-1,1]` into itself, solves the functional equation); `T` is Fréchet
differentiable at `f`; and the derivative has an eigenvalue `δ` with
`|δ - 4.669201609103| ≤ 2.5e-12`: Feigenbaum's first constant.

Not proved in this file: that the rest of the spectrum lies inside the unit disc
(hyperbolicity).  That is `lanford_theorem` in `Feigenbaum/FeigenbaumLanford.lean`.
-/

namespace Feigenbaum

/-- The stage enclosures, at the slightly larger radius used for the derivative. -/
theorem cert_stage : Hyp (ev fbL) ((106 / 10 ^ 21 : ℚ) : ℝ) ∧ Mem qBlit (qOf (ev fbL))
    ∧ Mem cBlit (cOf (ev fbL))
    ∧ Mem UBlit (dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL)))
    ∧ AllMem (fun i => Lfun (ev fbL) (e i)) 0 LElit :=
  stage_facts 120 32 fbL (cols.length - 1) pBlit qBlit cBlit GsBlit GqBlit UBlit LElit
    (106 / 10 ^ 21) pB_ok qB_ok cB_ok GsB_ok GqB_ok UB_ok LE_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem eig_cols_ok : ∀ i < bcols.length, (zcList 2 (bcols.getD i [])).length ≤ LElit.length
    ∧ bNorm (colBallE LElit vL deltaHat 2 i (bcols.getD i [])) ≤ 3 / 10 ^ 6 := by
  decide +kernel

/-- An eigenpair of the derivative at every point of the ball around the data. -/
theorem cert_eigen {f : X} (hf : ‖f - ev fbL‖ ≤ ((105 / 10 ^ 21 : ℚ) : ℝ)) :
    ∃ (v : X) (δ : ℝ), v ≠ 0 ∧ Lfun f v = δ • v
      ∧ |δ - (deltaHat : ℝ)| ≤ (((401 / 100) : ℚ) : ℝ) * (((6 / 10 ^ 13) : ℚ) : ℝ) := by
  obtain ⟨hH, hqm, -, hU, hLE⟩ := cert_stage
  exact eigen_of_cert fbL LElit (bNorm qBlit) (bNorm UBlit)
    (106 / 10 ^ 21) (105 / 10 ^ 21) hH hLE hqm.norm_le (by decide +kernel) (by decide +kernel)
    hU.norm_le hf (by decide +kernel) (by decide +kernel) vL deltaHat 2 bcols
    (401 / 100) (3 / 10 ^ 6) (6 / 10 ^ 15) (6 / 10 ^ 13) (22 / 10 ^ 14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) eig_cols_ok (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Lanford's theorem, with `δ`.**  The doubling operator `T` has a fixed point `f`; the
function `G f` is the Feigenbaum function; `T` is Fréchet differentiable at `f`; and its
derivative has the eigenvalue `δ = 4.669201609103…` (Feigenbaum's first constant). -/
theorem lanford_feigenbaum :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (δ : ℝ),
      T f = f ∧
      AnalyticOnNhd ℝ (G f) (Set.Icc (-1) 1) ∧ (∀ x, G f (-x) = G f x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, G f x ∈ Set.Icc (-1 : ℝ) 1) ∧
      G f 0 = 1 ∧ G f 1 = -(lam f) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, G f (G f (lam f * x)) = -(lam f) * G f x) ∧
      |lam f - 399535280523134489858 / 10 ^ 21| ≤ 11 / 10 ^ 20 ∧
      (∀ᶠ h in nhds f, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x))) ∧
      HasFDerivAt T L f ∧ v ≠ 0 ∧ L v = δ • v ∧
      |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13 := by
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
  obtain ⟨v, δ, hv, hLv, hδ⟩ := cert_eigen hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := fixed_point_function hHr hf hT
    (by decide +kernel) (96 / 100) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hev : ∀ᶠ h in nhds f, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      G (T h) x = -(lam h)⁻¹ * G h (G h (lam h * x)) := by
    filter_upwards [Metric.closedBall_mem_nhds f hpos] with h hh
    intro x hx
    have hh' : ‖h - f‖ ≤ ((106 / 10 ^ 21 : ℚ) : ℝ) - ((105 / 10 ^ 21 : ℚ) : ℝ) := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hh
    exact T_spec ((hf'.norm_sig hh').trans (by norm_num))
      ((hf'.norm_qOf hh').trans (by norm_num)) (by nlinarith [hx.1, hx.2])
  refine ⟨f, LL f hsf hqf, v, δ, hT, g1, g2, g3, g4, g5, g6, ?_, hev, hD, hv, ?_, ?_⟩
  · have ha := hHr.abs_lam hf
    rw [lam_ev] at ha
    have h2 : |lbQ fbL - 399535280523134489858 / 10 ^ 21| + 105 / 10 ^ 21 ≤ 11 / 10 ^ 20 := by decide +kernel
    have h3 := castLe h2
    push_cast at h3 ha
    have h4 := abs_sub_le (lam f) (lbQ fbL : ℝ) (399535280523134489858 / 10 ^ 21)
    linarith
  · rw [LL_apply]; exact hLv
  · have h2 : |deltaHat - 4669201609103 / 10 ^ 12| + 401 / 100 * (6 / 10 ^ 13) ≤ 25 / 10 ^ 13 := by
      decide +kernel
    have h3 := castLe h2
    push_cast at h3 hδ
    have h4 := abs_sub_le δ (deltaHat : ℝ) (4669201609103 / 10 ^ 12)
    linarith

/-- **Feigenbaum's `δ`**, short form: the doubling operator has a fixed point at which it is
Fréchet differentiable, and the derivative has the eigenvalue `δ = 4.669201609103…`. -/
theorem feigenbaum_delta :
    ∃ (f : X) (L : X →L[ℝ] X) (v : X) (δ : ℝ),
      T f = f ∧ HasFDerivAt T L f ∧ v ≠ 0 ∧ L v = δ • v ∧
      |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13 := by
  obtain ⟨f, L, v, δ, h1, -, -, -, -, -, -, -, -, h2, h3, h4, h5⟩ := lanford_feigenbaum
  exact ⟨f, L, v, δ, h1, h2, h3, h4, h5⟩

end Feigenbaum
