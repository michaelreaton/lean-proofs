module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of the discrete Deffuant–Weisbuch opinion chain: statements

J. Lorenz, *Fixed points in models of continuous opinion dynamics under bounded confidence*
(arXiv:0806.1587, 2008), §3.2–3.3.1, considers a population spread over opinion classes
`1, …, n` with a nonnegative integer bound of confidence `ε`.  The state is a distribution `p` in the
simplex, and one round is `p(t + 1) = p(t) B(p(t))` for the transition matrix `B = B^DW(p, ε)`
of §3.2; equation (7) of the paper writes the same round as `p(t + 1) = p(t) + Δp(t)`.  The paper
conjectures that the chain converges to a fixed point from every initial distribution (the same
conjecture is Conjecture 3.4.3 of the author's 2007 dissertation).

This file contains the definitions and the statements; the proofs are in `Solution`.  Classes
are indexed by `Fin n`, that is `0, …, n − 1`, where the paper writes `1, …, n`; distances and
midpoints do not change under the shift.  Conditions on half-integers are written without
fractions: `(i + j)/2 = k` is `i + j = 2k`, and `(i + j)/2 = k ± 1/2` is `i + j = 2k + 1` or
`i + j + 1 = 2k`.  Convergence is coordinate by coordinate, which on `Fin n → ℝ` is convergence
in every norm.
-/

@[expose] public section

namespace OpinionGrid

open Finset Filter Topology

/-- The simplex `S^{m-1}` of frequency vectors: nonnegative coordinates summing to one. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

variable {n : ℕ}

/-- Classes `i` and `j` interact: they are within the bound of confidence `ε` and are not equal
or adjacent, `2 ≤ |i − j| ≤ ε`. -/
def Near (ε : ℕ) (i j : Fin n) : Prop :=
  2 ≤ |(i : ℤ) - (j : ℤ)| ∧ |(i : ℤ) - (j : ℤ)| ≤ (ε : ℤ)

instance (ε : ℕ) (i j : Fin n) : Decidable (Near ε i j) := by
  unfold Near
  infer_instance

/-- Equation (7) of the paper: the change of the mass of class `k` in one round.  The first two
sums are the mass joining `k` (the midpoint of `i` and `j` is `k`, or is one of `k ± 1/2` and half
of the pair rounds to `k`); the last term is the mass leaving `k`. -/
noncomputable def delta (ε : ℕ) (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + j = 2 * k ∧ Near ε i j then p i * p j else 0)
    + (∑ i : Fin n, ∑ j : Fin n,
        if ((i : ℕ) + j = 2 * k + 1 ∨ (i : ℕ) + j + 1 = 2 * k) ∧ Near ε i j
        then 1 / 2 * (p i * p j) else 0)
    - p k * ∑ j : Fin n, if Near ε j k then p j else 0

/-- One round of the chain: `p(t + 1) = p(t) + Δp(t)`. -/
noncomputable def step (ε : ℕ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun k => p k + delta ε p k

/-- `p_m` for an integer label `m`, with the paper's convention `p_m = 0` when `m` is not a
class.  The bound on the index is given as an explicit term, not found by a tactic, so that the
definition elaborates to the same term wherever it is written out. -/
noncomputable def massAt (p : Fin n → ℝ) (m : ℤ) : ℝ :=
  if h : 0 ≤ m ∧ m < (n : ℤ) then p ⟨m.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0

/-- `π^i_m` of §3.2: the mass at label `m` if `|i − m| ≤ ε`, and zero otherwise. -/
noncomputable def confident (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) (m : ℤ) : ℝ :=
  if |(i : ℤ) - m| ≤ (ε : ℤ) then massAt p m else 0

/-- The off-diagonal entry of `B^DW`:
`B_ij = π^i_{2j−i−1} / 2 + π^i_{2j−i} + π^i_{2j−i+1} / 2`. -/
noncomputable def offDiag (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  confident ε p i (2 * (j : ℤ) - (i : ℤ) - 1) / 2
    + confident ε p i (2 * (j : ℤ) - (i : ℤ))
    + confident ε p i (2 * (j : ℤ) - (i : ℤ) + 1) / 2

/-- The Deffuant–Weisbuch transition matrix `B^DW(p, ε)` of §3.2: the entries above off the
diagonal, and `q_i = 1 − ∑_{j ≠ i} B_ij` on it. -/
noncomputable def transitionMatrix (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 - ∑ l ∈ Finset.univ.erase i, offDiag ε p i l else offDiag ε p i j

/-- One round of the chain as the paper defines it, equations (3) and (4):
`p(t + 1) = p(t) B^DW(p(t), ε)`, a row vector times the transition matrix. -/
noncomputable def matrixStep (ε : ℕ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, p i * transitionMatrix ε p i k

namespace Statement

/-- **Lorenz's conjecture, for the chain exactly as the paper defines it.**  For every number of
classes `n`, every nonnegative integer bound of confidence `ε` and every initial distribution `p`
in the simplex, the
interactive Markov chain `p(t + 1) = p(t) B^DW(p(t), ε)` converges, and its limit is a distribution
that the chain leaves fixed. -/
theorem matrix_chain_converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (matrixStep ε)^[t] p) atTop (𝓝 q) ∧ matrixStep ε q = q := by
  sorry

/-- **The matrix chain is equation (7).**  One round `p ↦ p B^DW(p, ε)` and one round
`p ↦ p + Δp` are the same map, on every real vector `p`. -/
theorem matrix_step_eq_step (ε : ℕ) : (matrixStep ε : (Fin n → ℝ) → Fin n → ℝ) = step ε := by
  sorry

/-- **Lorenz's conjecture for the Deffuant–Weisbuch chain.**  For every number of classes `n`,
every nonnegative integer bound of confidence `ε` and every initial distribution `p` in the
simplex, the orbit
`p, step p, step (step p), …` of equation (7) converges; the limit `q` is again a distribution and
is a fixed point of the chain. -/
theorem converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (step ε)^[t] p) atTop (𝓝 q) ∧ step ε q = q := by
  sorry

/-- **The chain maps the simplex to itself.** -/
theorem simplex_invariant (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) :
    step ε p ∈ simplex n := by
  sorry

/-- **The fixed points.**  A vector `p` of nonnegative masses (no normalisation is needed) is a
fixed point of the chain exactly when no two occupied classes interact: `p_k > 0` implies `p_m = 0` for every `m` with
`2 ≤ |k − m| ≤ ε`.  This is condition (8) of the paper. -/
theorem fixed_points (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    step ε p = p ↔ ∀ k m, 0 < p k → Near ε k m → p m = 0 := by
  sorry

end Statement

end OpinionGrid
