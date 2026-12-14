import Mathlib

/-!
# Latin rectangles: cubic imbalance bounds uniform in the number of rows (statement)

Source: Z. Li and V. Ganesh, *How Unbalanced Must a Latin Rectangle Be?*, arXiv:2611.06003v1.

* §2 (definitions). A `k × n` Latin rectangle (`k ≤ n`) is an array on `[n]` with no symbol
  repeated in a row or a column. `c_i(u)` is the column of symbol `u` in row `i`,
  `d(u, v) = ∑ᵢ |cᵢ(u) − cᵢ(v)|`, `t = k(n + 1)/3` and `I(L) = ∑_{u<v} |d(u, v) − t|`.
  Columns and symbols are numbered from `0` here; only differences of columns enter `d`, and
  relabelling symbols does not change `I` (the sum over `u < v` is a sum over unordered pairs).
* §7, Theorem 5 and Proposition 6: for every fixed `k`,
  `c_k ≤ liminf_n min I/n³ ≤ limsup_n min I/n³ ≤ D_k`, with `c_k` of order `k 4^{-k}` and
  `D_k ≤ √k/(6√2)`.
* §10, open problem (4), first sentence: *find the order in `k` of the constants in Theorem 5,
  between `k 4^{-k}` and `√k`.*

For each fixed positive `k`, the minimum imbalance divided by `n³` has a positive lower bound
and a finite upper bound as `n → ∞`, both independent of `k`. With `B k n` the minimum imbalance
of a `k × n` Latin rectangle, for every `k ≥ 1`

* `B k n ≥ (n³ − n)/12 − k n (n + 1)/6` for every `n ≥ k`;
* `B k n ≤ 6 n³` for every `n ≥ k (k⁵ + k)`;
* hence `1/12 ≤ liminf_n B k n / n³` and `limsup_n B k n / n³ ≤ 6`.

The first inequality, the constant `1/12` and the median-cut argument are due to
T. Valiyaparampil, *A uniform cubic lower bound for Latin rectangle imbalance*, Project Lemma,
release `latin-rectangle-imbalance-v1.0.0`, 1 December 2026, which includes a Lean proof. It is
re-proved here. The second inequality is the contribution of this development.

"Uniformly in `k`" means: the constants `1/12` and `6` do not depend on `k`; the error term
`k n (n + 1)/6` and the threshold `k (k⁵ + k)` do. This file does not prove that `lim_n B k n / n³` exists; `LatinImbalanceFullMain` does.

The point picture follows §2 and the authors' own Lean specification (§9): a rectangle is the
family of maps `u ↦ cᵢ(u)`. Each row is a permutation (`Equiv.Perm (Fin n)`), and the column
condition says that a symbol never occupies the same column in two rows.
-/

namespace LatinImbalance

/-- A `k × n` Latin rectangle in the point picture: `col i u` is the (zero-based) column of
symbol `u` in row `i`. Every row is a permutation of the columns, and no column holds the same
symbol in two different rows. -/
structure LatinRect (k n : ℕ) where
  col : Fin k → Equiv.Perm (Fin n)
  col_inj : ∀ u : Fin n, Function.Injective fun i => col i u

namespace LatinRect

variable {k n : ℕ}

/-- `d(u, v) = ∑ᵢ |cᵢ(u) − cᵢ(v)|`, the `ℓ¹` distance of the points of `u` and `v`. -/
def dist (L : LatinRect k n) (u v : Fin n) : ℚ :=
  ∑ i : Fin k, |((L.col i u : ℕ) : ℚ) - ((L.col i v : ℕ) : ℚ)|

end LatinRect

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

/-- The finite lower bound, for every rectangle. -/
def LowerBoundStatement : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k ≤ n → ∀ L : LatinRect k n,
    ((n : ℚ) ^ 3 - n) / 12 - (k : ℚ) * n * (n + 1) / 6 ≤ L.imbalance

/-- The finite upper bound: an explicit rectangle exists for every large width. -/
def UpperBoundStatement : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k * (k ^ 5 + k) ≤ n → ∃ L : LatinRect k n, L.imbalance ≤ 6 * (n : ℚ) ^ 3

/-- The answer to §10(4), first sentence: for every `k ≥ 1` the minimum imbalance satisfies
explicit cubic bounds whose leading constants `1/12` and `6` do not depend on `k`, and therefore
`1/12 ≤ liminf B k n / n³` and `limsup B k n / n³ ≤ 6`. -/
def MainStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ n : ℕ, k ≤ n → ((n : ℝ) ^ 3 - n) / 12 - (k : ℝ) * n * (n + 1) / 6 ≤ B k n) ∧
    (∀ n : ℕ, k * (k ^ 5 + k) ≤ n → B k n ≤ 6 * (n : ℝ) ^ 3) ∧
    (1 / 12 : ℝ) ≤ Filter.liminf (fun n : ℕ => B k n / (n : ℝ) ^ 3) Filter.atTop ∧
    Filter.limsup (fun n : ℕ => B k n / (n : ℝ) ^ 3) Filter.atTop ≤ 6

end LatinImbalance
