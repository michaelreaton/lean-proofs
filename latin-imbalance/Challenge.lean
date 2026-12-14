import Mathlib

/-!
# The limiting cubic imbalance of Latin rectangles: statements

Z. Li and V. Ganesh, *How Unbalanced Must a Latin Rectangle Be?*, arXiv:2611.06003v1.  In a
`k × n` Latin rectangle each row is a permutation of the same `n` symbols and no column repeats a
symbol.  `LatinRect k n` gives, for each row `i`, the permutation `col i` sending a symbol to its
column (numbered from `0`); `dist` is `d(u, v) = ∑ᵢ |cᵢ(u) − cᵢ(v)|`, `target` is
`t = k(n + 1)/3`, `imbalance` is `I(L) = ∑_{u<v} |d(u, v) − t|` of their §2, and `B k n` is the
least imbalance of a `k × n` Latin rectangle.  Problem (4) of their §10 asks for the order in `k`
of the constants bounding `B k n / n³` as `n → ∞` at fixed `k`.

`coefficient k` is the infimum, over widths `m ≥ 1` and `k`-tuples `p` of permutations of `[m]`
(templates, which may repeat a symbol in a column), of `energy p + k/(2m)`.
`LimitStatement` says that for every `k ≥ 1`, `B k n / n³` converges to `coefficient k`, with
`coefficient k − 5k/(6n) ≤ B k n / n³ ≤ coefficient k + k/(2√n) + 2k²/n` for every `n ≥ k`.
Li and Ganesh prove convergence for `k = 2` (Proposition 10).  The lower constant `1/12` and the
median-cut argument are T. Valiyaparampil's (Project Lemma, release
`latin-rectangle-imbalance-v1.0.0`, 1 December 2026, with a Lean proof) and are re-proved here.
The bounds `coefficient k ≤ 6` and `B k n ≤ 17/2 · n³` in `LimitStatement` are superseded by
`RefinementStatement`: subadditivity of `coefficient`, `coefficient k ≤ (2/3) Φ(k)` with
`Φ(k) = k⁻² ∑_{s<k} gcd(s, k)²`, `coefficient k ≤ 2`, `B k n ≤ 9/2 · n³` for `n ≥ k²` and
`B k n ≤ 6 n³` for `3n ≥ 2k²`.  `RepairStatement` is the lemma that changes any `k` permutations
of `[n]`, `k ≤ n`, into the rows of a Latin rectangle moving every entry by at most `2(k − 1)`
columns.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace LatinImbalance

/-- A `k × n` Latin rectangle in the point picture: `col i u` is the (zero-based) column of
symbol `u` in row `i`. Every row is a permutation of the columns, and no column holds the same
symbol in two different rows. -/
structure LatinRect (k n : ℕ) where
  col : Fin k → Equiv.Perm (Fin n)
  col_inj : ∀ u : Fin n, Function.Injective fun i => col i u

end LatinImbalance

namespace LatinImbalance.LatinRect

variable {k n : ℕ} in
/-- `d(u, v) = ∑ᵢ |cᵢ(u) − cᵢ(v)|`, the `ℓ¹` distance of the points of `u` and `v`. -/
def dist (L : LatinRect k n) (u v : Fin n) : ℚ :=
  ∑ i : Fin k, |((L.col i u : ℕ) : ℚ) - ((L.col i v : ℕ) : ℚ)|

end LatinImbalance.LatinRect

namespace LatinImbalance

/-- The target distance `t = k (n + 1) / 3`. -/
def target (k n : ℕ) : ℚ := (k : ℚ) * ((n : ℚ) + 1) / 3

/-- The imbalance `I(L) = ∑_{u < v} |d(u, v) − t|`. -/
def LatinRect.imbalance {k n : ℕ} (L : LatinRect k n) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then |L.dist u v - target k n| else 0

instance (k n : ℕ) : Finite (LatinRect k n) :=
  Finite.of_injective (fun L : LatinRect k n => L.col) (by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    cases h
    rfl)

/-- `B k n`, the minimum imbalance of a `k × n` Latin rectangle (an infimum over a finite type;
it is attained whenever `k ≤ n`). -/
noncomputable def B (k n : ℕ) : ℝ := ⨅ L : LatinRect k n, ((L.imbalance : ℚ) : ℝ)

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Finset in
/-- `G m = ∑_{t<m} gcd(t, m)²`. -/
def Gsum (m : ℕ) : ℕ := ∑ t ∈ range m, (Nat.gcd t m) ^ 2

open Finset in
/-- `Φ m = G(m)/m²`. -/
def Phi (m : ℕ) : ℚ := (Gsum m : ℚ) / (m : ℚ) ^ 2

end LatinImbalance

namespace LatinImbalanceFull

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Normalized points, using the midpoint of each column interval. -/
noncomputable def points {k m : ℕ} (p : Fin k → Equiv.Perm (Fin m)) (x : Fin m)
    (i : Fin k) : ℝ := ((p i x).val + (1/2 : ℝ)) / m

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Twice the pair cost before averaging and halving, with limiting target k/3. -/
noncomputable def deviation {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  |(∑ i, |x i - y i|) - (k : ℝ) / 3|

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Independent draws with replacement, including the diagonal. -/
noncomputable def energy {k m : ℕ} (p : Fin k → Equiv.Perm (Fin m)) : ℝ :=
  (𝔼 x, 𝔼 y, deviation (points p x) (points p y)) / 2

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Finite variational formula. The correction covers discretization within cells. -/
noncomputable def coefficient (k : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ p : Fin k → Equiv.Perm (Fin m),
    a = energy p + (k : ℝ) / (2 * m)}

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Simultaneous repair of arbitrary rankings into a Latin rectangle. -/
def RepairStatement : Prop :=
  ∀ k n : ℕ, k ≤ n → ∀ p : Fin k → Equiv.Perm (Fin n), ∃ L : LatinRect k n,
    ∀ i x, |((L.col i x).val : ℝ) - (p i x).val| ≤ 2 * ((k : ℝ) - 1)

open LatinImbalance Filter in
open scoped BigOperators Topology in
/-- Effective convergence, including an upper bound at quadratic width. -/
def LimitStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (1 / 12 : ℝ) ≤ coefficient k ∧ coefficient k ≤ 6 ∧
    Tendsto (fun n : ℕ => B k n / (n : ℝ)^3) atTop (𝓝 (coefficient k)) ∧
    (∀ n : ℕ, k ≤ n →
      coefficient k - 5 * k / (6 * (n : ℝ)) ≤ B k n / (n : ℝ)^3 ∧
      B k n / (n : ℝ)^3 ≤ coefficient k + k / (2 * Real.sqrt n) + 2 * (k : ℝ)^2 / n) ∧
    (∀ n : ℕ, k^2 ≤ n → B k n ≤ (17 / 2 : ℝ) * (n : ℝ)^3)

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open LatinImbalance in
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

namespace LatinImbalanceFull.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open LatinImbalance Filter in
open scoped Topology in
variable {k n : ℕ} in
/-- **The limit and its rate.**  For every `k ≥ 1`, `B k n / n³` converges to
`coefficient k`, which is at least `1/12` (Valiyaparampil's constant, re-proved), and
`coefficient k − 5k/(6n) ≤ B k n / n³ ≤ coefficient k + k/(2√n) + 2k²/n` for every
`n ≥ k`.  The bounds `coefficient k ≤ 6` and `17/2` in `LimitStatement` are superseded
by `refinement`. -/
theorem main : LimitStatement := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open LatinImbalance in
/-- **A bound independent of the row count.**  `coefficient` is subadditive,
`coefficient k ≤ (2/3) Φ(k)` and `coefficient k ≤ 2` for every `k ≥ 1`, and
`B k n ≤ 9/2 · n³` for `n ≥ k²` and `B k n ≤ 6 n³` for `3n ≥ 2k²`. -/
theorem refinement : RefinementStatement := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open LatinImbalance Finset in
variable {k n : ℕ} in
/-- **Repair.**  Any `k` permutations of `[n]`, `k ≤ n`, can be changed into the rows of a
`k × n` Latin rectangle while moving every entry by at most `2(k − 1)` columns. -/
theorem repair : RepairStatement := by
  sorry

end LatinImbalanceFull.Statement
