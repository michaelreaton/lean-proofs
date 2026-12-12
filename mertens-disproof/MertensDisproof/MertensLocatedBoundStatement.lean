module

public import MertensDisproof.MertensLocatedStatement

@[expose] public section

/-!
# Statements: an explicit bound below which the Mertens conjecture fails

Mathlib-only vocabulary for `MertensDisproof/MertensLocatedBound.lean`.  `mertens` is the summatory Möbius
function on real arguments from `MertensLocatedStatement`.

The bound proved there, `exp(10^238)`, is far weaker than the literature: Kim and Nguyen
(2024/25) give `exp(1.96 × 10^19)` and Pintz (1987) gave
`exp(3.21 × 10^64)`.  This one is checked by the Lean kernel with no hypotheses, on the
three standard axioms.
-/

namespace MertensDisproof.MertensLocated

/-- Some real `x` with `1 ≤ x ≤ e^U` has `|M(x)| > √x`. -/
def MertensCounterexampleBelow (U : ℝ) : Prop :=
  ∃ x : ℝ, 1 ≤ x ∧ x ≤ Real.exp U ∧ √x < |(mertens x : ℝ)|

/-- The integer `n` violates the Mertens bound: `M(n)² > n`, that is `|M(n)| > √n`. -/
def IsMertensViolation (n : ℕ) : Prop := (n : ℤ) < (mertens n) ^ 2

/-- The least integer violating the Mertens bound exists and is at most `e^U`. -/
def LeastMertensViolationBelow (U : ℝ) : Prop :=
  ∃ n₀ : ℕ, IsMertensViolation n₀ ∧ (∀ m : ℕ, m < n₀ → ¬ IsMertensViolation m) ∧
    (n₀ : ℝ) ≤ Real.exp U

end MertensDisproof.MertensLocated
