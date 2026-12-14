import LatinImbalance.LatinImbalanceMain

/-!
# Effective convergence of the minimum Latin imbalance

Li and Ganesh, arXiv:2611.06003v1, §§2, 7–10. We use their unordered-pair
objective via the existing inverse-row specification. Proposition 10 proves
convergence for two rows. Here the auxiliary finite templates can have
repeated columns across rows, even more rows than columns. Only the
templates are relaxed. The minimum B is over genuine Latin rectangles.
-/

namespace LatinImbalanceFull

open LatinImbalance Filter
open scoped BigOperators Topology

/-- Normalized points, using the midpoint of each column interval. -/
noncomputable def points {k m : ℕ} (p : Fin k → Equiv.Perm (Fin m)) (x : Fin m)
    (i : Fin k) : ℝ := ((p i x).val + (1/2 : ℝ)) / m

/-- Twice the pair cost before averaging and halving, with limiting target k/3. -/
noncomputable def deviation {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  |(∑ i, |x i - y i|) - (k : ℝ) / 3|

/-- Independent draws with replacement, including the diagonal. -/
noncomputable def energy {k m : ℕ} (p : Fin k → Equiv.Perm (Fin m)) : ℝ :=
  (𝔼 x, 𝔼 y, deviation (points p x) (points p y)) / 2

/-- Finite variational formula. The correction covers discretization within cells. -/
noncomputable def coefficient (k : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ p : Fin k → Equiv.Perm (Fin m),
    a = energy p + (k : ℝ) / (2 * m)}

/-- Simultaneous repair of arbitrary rankings into a Latin rectangle. -/
def RepairStatement : Prop :=
  ∀ k n : ℕ, k ≤ n → ∀ p : Fin k → Equiv.Perm (Fin n), ∃ L : LatinRect k n,
    ∀ i x, |((L.col i x).val : ℝ) - (p i x).val| ≤ 2 * ((k : ℝ) - 1)

/-- Effective convergence, including an upper bound at quadratic width. -/
def LimitStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (1 / 12 : ℝ) ≤ coefficient k ∧ coefficient k ≤ 6 ∧
    Tendsto (fun n : ℕ => B k n / (n : ℝ)^3) atTop (𝓝 (coefficient k)) ∧
    (∀ n : ℕ, k ≤ n →
      coefficient k - 5 * k / (6 * (n : ℝ)) ≤ B k n / (n : ℝ)^3 ∧
      B k n / (n : ℝ)^3 ≤ coefficient k + k / (2 * Real.sqrt n) + 2 * (k : ℝ)^2 / n) ∧
    (∀ n : ℕ, k^2 ≤ n → B k n ≤ (17 / 2 : ℝ) * (n : ℝ)^3)

end LatinImbalanceFull
