import SixCell

/-!
# Universal optimality of the 600-cell: proofs

Each theorem of `Challenge` is proved here from the library `SixCell`, which makes the same
definitions and develops the proofs.
-/

namespace SixCell.Statement

open Set Filter Topology in
/-- Cohn and Kumar, Theorem 1.2 for the regular 600-cell. -/
theorem cohn_kumar :
    OnSphere vertices ∧
    ∀ f : ℝ → ℝ, CompletelyMonotone f → ∀ x : Cloud, OnSphere x →
      energy f vertices ≤ energy f x ∧
      (Strict f → (energy f x = energy f vertices ↔
        ∃ L : V ≃ₗᵢ[ℝ] V, Set.range (fun i => L (vertices i)) = Set.range x)) :=
  _root_.SixCell.cohn_kumar

end SixCell.Statement
