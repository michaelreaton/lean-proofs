module

public import MertensDisproof

/-!
# The Mertens conjecture is false: proofs

Each theorem of `Challenge` is proved here from the library `MertensDisproof`, which makes the same
definitions and develops the proofs.
-/

@[expose] public section

namespace MertensDisproof

open Filter

/-- Some real `x` with `1 ≤ x ≤ e^U` has `|M(x)| > √x`. -/
def MertensCounterexampleBelow (U : ℝ) : Prop :=
  ∃ x : ℝ, 1 ≤ x ∧ x ≤ Real.exp U ∧ √x < |(mertens x : ℝ)|

/-- The integer `n` violates the Mertens bound: `M(n)² > n`, that is `|M(n)| > √n`. -/
def IsMertensViolation (n : ℕ) : Prop := (n : ℤ) < (mertens n) ^ 2

/-- The least integer violating the Mertens bound exists and is at most `e^U`. -/
def LeastMertensViolationBelow (U : ℝ) : Prop :=
  ∃ n₀ : ℕ, IsMertensViolation n₀ ∧ (∀ m : ℕ, m < n₀ → ¬ IsMertensViolation m) ∧
    (n₀ : ℝ) ≤ Real.exp U

namespace Statement

/-- The Mertens conjecture `|M(x)| < √x` for all `x > 1` is false. -/
theorem mertensConjecture_false : ¬ MertensConjecture :=
  MertensDisproof.mertensConjecture_false

/-- `|M(x)| > 1.09 √x` for arbitrarily large `x`, where `M` is the Mertens function. -/
theorem mertens_large (X : ℝ) : ∃ x : ℝ, X < x ∧ (109 / 100 : ℝ) * √x < |(mertens x : ℝ)| :=
  MertensDisproof.mertens_large X

/-- `M(x) > 1.09 √x` for arbitrarily large `x`. -/
theorem mertens_frequently_gt_109 :
    ∃ᶠ x : ℝ in atTop, (109 / 100 : ℝ) * √x < (mertens x : ℝ) :=
  MertensDisproof.mertens_frequently_gt_109

/-- `M(x) < -1.09 √x` for arbitrarily large `x`. -/
theorem mertens_frequently_lt_109 :
    ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < -(109 / 100 : ℝ) * √x :=
  MertensDisproof.mertens_frequently_lt_109

/-- **Odlyzko–te Riele (1985)**, in the form `limsup M(x)/√x > 1.06` and `liminf M(x)/√x < -1.009`:
there are `c > 1.06` with `M(x) > c √x` for arbitrarily large `x`, and `c < -1.009` with
`M(x) < c √x` for arbitrarily large `x`. -/
theorem odlyzko_te_riele :
    (∃ c > (1.06 : ℝ), ∃ᶠ x : ℝ in atTop, c * √x < (mertens x : ℝ)) ∧
      ∃ c < (-1.009 : ℝ), ∃ᶠ x : ℝ in atTop, (mertens x : ℝ) < c * √x :=
  MertensDisproof.odlyzko_te_riele

/-- **The Mertens conjecture fails below `exp(10^238)`.**  Some real `x` with
`1 ≤ x ≤ exp(10^238)` has `|M(x)| > √x`.  Far weaker than the literature (Kim and Nguyen
`exp(1.96 × 10^19)`; Pintz `exp(3.21 × 10^64)`), but kernel-checked with no hypotheses. -/
theorem mertens_counterexample_below : MertensCounterexampleBelow (10 ^ 238) :=
  MertensLocated.mertens_counterexample_below

/-- An integer `n` with `1 ≤ n ≤ exp(10^238)` and `M(n)² > n`. -/
theorem mertens_nat_counterexample_below :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (10 ^ 238) ∧ IsMertensViolation n :=
  MertensLocated.mertens_nat_counterexample_below

/-- **The least counterexample.**  The least integer `n₀` with `M(n₀)² > n₀` (equivalently
`|M(n₀)| > √n₀`) exists and is at most `exp(10^238)`. -/
theorem least_mertens_violation_below : LeastMertensViolationBelow (10 ^ 238) :=
  MertensLocated.least_mertens_violation_below

end Statement

end MertensDisproof
