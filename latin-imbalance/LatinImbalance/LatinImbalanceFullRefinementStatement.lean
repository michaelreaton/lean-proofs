import LatinImbalance.LatinImbalanceFullStatement

/-! # Stronger bounds from stacking relaxed templates and refining folded orders -/

namespace LatinImbalanceFull
open LatinImbalance

/-- The coefficient is subadditive. A single folded block gives the bound
in terms of the normalized sum of squared gcds, and splitting gives a
uniform bound. Both finite estimates concern actual Latin rectangles. -/
def RefinementStatement : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → coefficient (a+b) ≤ coefficient a + coefficient b) ∧
  (∀ k : ℕ, 1 ≤ k → coefficient k ≤ 2 / 3 * (Phi k : ℝ)) ∧
  (∀ k : ℕ, 1 ≤ k → coefficient k ≤ 2) ∧
  (∀ k n : ℕ, 1 ≤ k → k^2 ≤ n → B k n ≤ (9/2 : ℝ) * (n : ℝ)^3) ∧
  (∀ k n : ℕ, 1 ≤ k → 2 * k^2 ≤ 3 * n → B k n ≤ 6 * (n : ℝ)^3)

end LatinImbalanceFull
