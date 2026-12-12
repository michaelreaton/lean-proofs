import Feigenbaum.FeigenbaumDelta
import Feigenbaum.FeigenbaumHypCheck
import Feigenbaum.FeigenbaumHypData

/-!
# The hyperbolicity certificate

The kernel checks, in exact rational arithmetic, that `rcols` is the inverse of `scols`
(`hyp_SR_ok`) and that every column of `R D₀ S` has `ℓ¹` norm at most `15984 / 10 ^ 5`
(`hyp_cols_ok`), where `D₀` is the deflated derivative of the doubling operator at the data.
`cert_decay` then gives the decay `‖Dⁿ x‖ ≤ 5 * 432 * (4 / 25)ⁿ ‖x‖` of the deflated
derivative `D` at every point of the ball, for every vector within `4812 / 10 ^ 15` of `vL`.
`cert_eigen_strong` is `cert_eigen` with the eigenvector exposed.
-/

namespace Feigenbaum

theorem hyp_SR_ok : ∀ k < rcols.length, (rcols.getD k []).length ≤ scols.length
    ∧ bNorm (bAdd (bComb (rcols.getD k []) (scols.map bConst))
        (bConst (psmul (-1) (unitL k)))) ≤ 0 := by
  decide +kernel

theorem hyp_cols_ok : ∀ k < scols.length, (scols.getD k []).length ≤ LElit.length
    ∧ (deflL vL 2 (bComb (scols.getD k []) LElit).1).length ≤ rcols.length
    ∧ bNorm (bComb (deflL vL 2 (bComb (scols.getD k []) LElit).1) (rcols.map bConst))
        + 432 * (73 / 10 * (bComb (scols.getD k []) LElit).2) ≤ 15984 / 10 ^ 5 := by
  decide +kernel

/-- An eigenpair of the derivative at every point of the ball around the data, with the
eigenvector in the form `ev vL + zcL 2 y`. -/
theorem cert_eigen_strong {f : X} (hf : ‖f - ev fbL‖ ≤ ((105 / 10 ^ 21 : ℚ) : ℝ)) :
    ∃ y : X, ‖y‖ ≤ (((401 / 100) : ℚ) : ℝ) * (((6 / 10 ^ 13) : ℚ) : ℝ)
      ∧ Lfun f (ev vL + zcL 2 y) = ((deltaHat : ℝ) + y 2) • (ev vL + zcL 2 y) := by
  obtain ⟨hH, hqm, -, hU, hLE⟩ := cert_stage
  exact eigen_of_cert_strong fbL LElit (bNorm qBlit) (bNorm UBlit)
    (106 / 10 ^ 21) (105 / 10 ^ 21) hH hLE hqm.norm_le (by decide +kernel) (by decide +kernel)
    hU.norm_le hf (by decide +kernel) (by decide +kernel) vL deltaHat 2 bcols
    (401 / 100) (3 / 10 ^ 6) (6 / 10 ^ 15) (6 / 10 ^ 13) (22 / 10 ^ 14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) eig_cols_ok (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Decay of the powers of the deflated derivative at every point `f` of the ball, for every
vector `v` within `4812 / 10 ^ 15` of the data `vL`. -/
theorem cert_decay {f v : X} (hf : ‖f - ev fbL‖ ≤ ((105 / 10 ^ 21 : ℚ) : ℝ))
    (hv : ‖v - ev vL‖ ≤ ((4812 / 10 ^ 15 : ℚ) : ℝ)) (hsf : ‖sig (lam f)‖ ≤ 1) (hqf : ‖qOf f‖ ≤ 1) :
    (∀ (n : ℕ) (x : X),
      ‖(((deflOp EL (psiL 2 ((vL.getD 2 0 : ℚ) : ℝ)) 1 v).comp (LL f hsf hqf)) ^ n) x‖
        ≤ ((5 : ℚ) : ℝ) * ((432 : ℚ) : ℝ) * ((4 / 25 : ℚ) : ℝ) ^ n * ‖x‖)
    ∧ (∀ x, |psiL 2 ((vL.getD 2 0 : ℚ) : ℝ) x| ≤ ((1 : ℚ) : ℝ) * ‖x‖)
    ∧ (∀ x, ‖LL f hsf hqf x‖ ≤ (((111 / 5 : ℚ) : ℝ) + ((22 / 10 ^ 14 : ℚ) : ℝ)) * ‖x‖)
    ∧ ‖v‖ ≤ ((norm1 vL : ℚ) : ℝ) + ((4812 / 10 ^ 15 : ℚ) : ℝ) := by
  obtain ⟨hH, hqm, -, hU, hLE⟩ := cert_stage
  exact hyp_of_cert fbL LElit (bNorm qBlit) (bNorm UBlit)
    (106 / 10 ^ 21) (105 / 10 ^ 21) hH hLE hqm.norm_le (by decide +kernel) (by decide +kernel)
    hU.norm_le hf (by decide +kernel) (by decide +kernel) vL 2 scols rcols
    (22 / 10 ^ 14) (4812 / 10 ^ 15) (1) (73 / 10) (111 / 5) (432) (5) (15984 / 10 ^ 5) (4 / 25)
    hv (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hyp_SR_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hyp_cols_ok (by decide +kernel)
    (by decide +kernel) hsf hqf

end Feigenbaum
