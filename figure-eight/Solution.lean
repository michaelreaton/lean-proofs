import FigureEight

/-!
# A Newtonian choreography near the figure eight: proofs

Each theorem of `Challenge` is proved here from the library `FigureEight`, which makes the same
definitions and develops the proofs.
-/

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
              ((‖x (t + 2 * π * (j : ℕ) / 3) - x (t + 2 * π * (i : ℕ) / 3)‖ : ℂ) ^ 3)) t :=
  _root_.FigureEight.figure_eight_choreography

end FigureEight.Statement
