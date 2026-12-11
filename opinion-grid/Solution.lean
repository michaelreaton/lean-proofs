module

public import OpinionGrid

/-!
# Convergence of the discrete Deffuant–Weisbuch opinion chain: proofs

Each theorem of `Challenge` is proved here from the library `OpinionGrid`, which makes the same
definitions and develops the proofs.
-/

@[expose] public section

namespace OpinionGrid

open Finset Filter Topology

variable {n : ℕ}

namespace Statement

/-- **Lorenz's conjecture, for the chain exactly as the paper defines it.**  For every number of
classes `n`, every nonnegative integer bound of confidence `ε` and every initial distribution `p`
in the simplex, the
interactive Markov chain `p(t + 1) = p(t) B^DW(p(t), ε)` converges, and its limit is a distribution
that the chain leaves fixed. -/
theorem matrix_chain_converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (matrixStep ε)^[t] p) atTop (𝓝 q) ∧ matrixStep ε q = q :=
  deffuantWeisbuch_matrix_chain_converges n ε p hp

/-- **The matrix chain is equation (7).**  One round `p ↦ p B^DW(p, ε)` and one round
`p ↦ p + Δp` are the same map, on every real vector `p`. -/
theorem matrix_step_eq_step (ε : ℕ) : (matrixStep ε : (Fin n → ℝ) → Fin n → ℝ) = step ε :=
  matrixStep_eq_step ε

/-- **Lorenz's conjecture for the Deffuant–Weisbuch chain.**  For every number of classes `n`,
every nonnegative integer bound of confidence `ε` and every initial distribution `p` in the
simplex, the orbit
`p, step p, step (step p), …` of equation (7) converges; the limit `q` is again a distribution and
is a fixed point of the chain. -/
theorem converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (step ε)^[t] p) atTop (𝓝 q) ∧ step ε q = q :=
  deffuantWeisbuch_converges n ε p hp

/-- **The chain maps the simplex to itself.** -/
theorem simplex_invariant (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) :
    step ε p ∈ simplex n :=
  step_mem_simplex ε hp

/-- **The fixed points.**  A vector `p` of nonnegative masses (no normalisation is needed) is a
fixed point of the chain exactly when no two occupied classes interact: `p_k > 0` implies `p_m = 0` for every `m` with
`2 ≤ |k − m| ≤ ε`.  This is condition (8) of the paper. -/
theorem fixed_points (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    step ε p = p ↔ ∀ k m, 0 < p k → Near ε k m → p m = 0 :=
  step_eq_self_iff ε hp

end Statement

end OpinionGrid
