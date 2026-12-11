module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic

/-
# Quadratic stochastic operators: the definitions

A quadratic stochastic operator on `m` types sends a frequency vector `x` to
`V(x)_k = ∑_{i,j} P_{ij,k} x_i x_j`, formula (1) of Ganikhodzhaev–Rozikov, *Quadratic stochastic
operators: results and open problems* (arXiv:0902.4207).  This file contains the definitions that
other files share, over `ℝ`, and nothing about any particular operator:

* `QSO m`                  a quadratic stochastic operator on `m` types (its heredity coefficients);
* `simplex m`              the frequency vectors: nonnegative coordinates summing to one;
* `QSO.op`                 the operator `V(x)_k = ∑_{i,j} P_{ij,k} x_i x_j`;
* `QSO.op_mem_simplex`     the operator maps the simplex to itself;
* `QSO.Regular`            every trajectory that starts in the simplex converges;
* `isClosed_simplex`       the simplex is closed.

Convention.  The operator is the full double sum over ordered pairs `(i, j)`.  The definitions are
stated for every `m : ℕ`; for `m = 0` the simplex is empty and for `m = 1` it is a single point.
-/

@[expose] public section

namespace OpinionGrid

open Finset Filter Topology

/-- A quadratic stochastic operator on `m` types, given by its heredity coefficients
`P i j k` = the probability that parents of types `i` and `j` have an offspring of type `k`. -/
structure QSO (m : ℕ) where
  /-- The heredity coefficients `P_{ij,k}`. -/
  P : Fin m → Fin m → Fin m → ℝ
  symm : ∀ i j k, P i j k = P j i k
  nonneg : ∀ i j k, 0 ≤ P i j k
  sum_one : ∀ i j, ∑ k, P i j k = 1

variable {m : ℕ}

/-- The simplex `S^{m-1}` of frequency vectors: nonnegative coordinates summing to one. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

/-- The evolution operator `V(x)_k = ∑_{i,j} P_{ij,k} x_i x_j`. -/
def QSO.op (Q : QSO m) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k => ∑ i, ∑ j, Q.P i j k * x i * x j

/-- The operator maps the simplex to itself. -/
theorem QSO.op_mem_simplex (Q : QSO m) {x : Fin m → ℝ} (hx : x ∈ simplex m) :
    Q.op x ∈ simplex m := by
  refine ⟨fun k => ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Q.nonneg i j k) (hx.1 i)) (hx.1 j)
  · have hrow : ∀ i, ∑ k, ∑ j, Q.P i j k * x i * x j = x i := by
      intro i
      rw [Finset.sum_comm]
      have hj : ∀ j, ∑ k, Q.P i j k * x i * x j = x i * x j := by
        intro j
        rw [← Finset.sum_mul, ← Finset.sum_mul, Q.sum_one, one_mul]
      simp only [hj, ← Finset.mul_sum, hx.2, mul_one]
    change ∑ k, ∑ i, ∑ j, Q.P i j k * x i * x j = 1
    rw [Finset.sum_comm]
    simp only [hrow, hx.2]

/-- A quadratic stochastic operator is **regular** when every trajectory that starts in the simplex
converges.  The limit may depend on the starting point. -/
def QSO.Regular (Q : QSO m) : Prop :=
  ∀ x ∈ simplex m, ∃ l : Fin m → ℝ, Tendsto (fun n : ℕ => Q.op^[n] x) atTop (𝓝 l)

/-- The simplex is closed. -/
theorem isClosed_simplex (m : ℕ) : IsClosed (simplex m) := by
  have h : simplex m = (⋂ k, {x : Fin m → ℝ | 0 ≤ x k}) ∩ {x | ∑ k, x k = 1} := by
    ext x
    simp [simplex]
  rw [h]
  exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)

end OpinionGrid
