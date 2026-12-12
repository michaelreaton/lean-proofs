import Mathlib

/-!
# A Newtonian choreography near the figure eight: statement

Three bodies of mass `1` at `x(t)`, `x(t + 2π/3)`, `x(t + 4π/3)` in the plane `ℂ`, under Newton's
law of gravitation with `G = 1`.  `figureEightApprox` is an explicit trigonometric polynomial
`3^{-1/6} ∑_{k=-40}^{40} c_k e^{ikt}` with rational `c_k` (54 of them nonzero), read from the integer
list `bL` at scale `4503599627564499`; it approximates the figure-eight orbit found numerically by
Moore and proved to exist by Chenciner and Montgomery.  The statement does not identify the
solution with that orbit.

This file contains the definitions and the statement; the proof is in `Solution`.
-/

namespace FigureEight

/-- A finitely supported integer sequence. -/
abbrev FS := ℤ × List ℤ

end FigureEight

namespace FigureEight.Data

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open FigureEight in
def bL : FS :=
  ((-40 : ℤ),
    [-3959840, 0, 10985724, 18222907, 0, -50343125, -84073432, 0, 232944096, 386180733, 0,
      -1073256737, -1799080752, 0, 5016771994, 8337656225, 0, -23357587325, -39368255784, 0,
      110878601060, 185008989769, 0, -525143382128, -893149633296, 0, 2559964105804,
      4302886954262, 0, -12529478562579, -21694656716310, 0, 64703398089328, 110733267662563, 0,
      -341786431975610, -602638475386224, 0, 1824206140052854, 2963550958119043, 0,
      -2963550958119043, 1824206140052854, 0, -602638475386224, 341786431975610, 0,
      -110733267662563, 64703398089328, 0, -21694656716310, 12529478562579, 0, -4302886954262,
      2559964105804, 0, -893149633296, 525143382128, 0, -185008989769, 110878601060, 0,
      -39368255784, 23357587325, 0, -8337656225, 5016771994, 0, -1799080752, 1073256737, 0,
      -386180733, 232944096, 0, -84073432, 50343125, 0, -18222907, 10985724, 0, -3959840])

end FigureEight.Data

namespace FigureEight

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Complex Real Data in
/-- Fourier coefficients of the approximation, `c_k` for `k = i - 40`, before the rescaling by
`3^{-1/6}`. -/
def approxCoeff (i : ℕ) : ℚ := (bL.2.getD i 0 : ℚ) / (((i : ℤ) - 40 : ℤ) * (4503599627564499 : ℚ))

open Complex Real Data in
/-- The explicit approximation `3^{-1/6} ∑_{k=-40}^{40} c_k e^{ikt}` of the figure eight. -/
noncomputable def figureEightApprox (t : ℝ) : ℂ :=
  (((3 : ℝ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) *
    ∑ i ∈ Finset.range 81, (approxCoeff i : ℂ) * Complex.exp ((((i : ℝ) - 40) * t : ℝ) * I)

end FigureEight

namespace FigureEight.Statement

open Complex Real Data in
/-- **The figure-eight choreography.** There is a `2π`-periodic curve `x` in the plane `ℂ` such
that three unit masses at `q i t = x (t + 2π i / 3)` (`i = 0, 1, 2`) satisfy Newton's equations of
gravitation with `G = 1`, never collide, and `x` stays within `10⁻⁷` of `figureEightApprox`. -/
theorem figure_eight_choreography :
    ∃ x : ℝ → ℂ,
      (∀ t, x (t + 2 * π) = x t) ∧
      (∀ t, ‖x t - figureEightApprox t‖ ≤ 1 / 10 ^ 7) ∧
      (∀ (i j : Fin 3) (t : ℝ), i ≠ j →
        x (t + 2 * π * (i : ℕ) / 3) ≠ x (t + 2 * π * (j : ℕ) / 3)) ∧
      ∃ v : ℝ → ℂ, ∀ (i : Fin 3) (t : ℝ),
        HasDerivAt (fun s => x (s + 2 * π * (i : ℕ) / 3)) (v (t + 2 * π * (i : ℕ) / 3)) t ∧
        HasDerivAt (fun s => v (s + 2 * π * (i : ℕ) / 3))
          (∑ j ∈ Finset.univ.erase i,
            (x (t + 2 * π * (j : ℕ) / 3) - x (t + 2 * π * (i : ℕ) / 3)) /
              ((‖x (t + 2 * π * (j : ℕ) / 3) - x (t + 2 * π * (i : ℕ) / 3)‖ : ℂ) ^ 3)) t := by
  sorry

end FigureEight.Statement
