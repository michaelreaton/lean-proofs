module

public import Mathlib

@[expose] public section

/-!
# Simultaneous almost periods of finitely many characters

For finitely many real frequencies `γ` there are arbitrarily large natural numbers `n` with all
`exp (i γ n)` close to `1` (pigeonhole on a torus, in the form of sequential compactness).
This is the recurrence step in the disproof of the Mertens conjecture.
-/

namespace MertensDisproof

open Complex Filter Topology

theorem norm_cexp_I_mul_real (x : ℝ) : ‖cexp (I * x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

/-- Arbitrarily large simultaneous almost periods. -/
theorem exists_almost_period (Q : Finset ℝ) {η : ℝ} (hη : 0 < η) (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ ∀ γ ∈ Q, ‖cexp (I * γ * n) - 1‖ < η := by
  classical
  set M : ℕ := N0 + 1 with hM
  let v : ℕ → (Q → ℂ) := fun m γ => cexp (I * ((γ : ℝ) * (m * M : ℕ) : ℝ))
  have hv : ∀ m, v m ∈ Metric.closedBall (0 : Q → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro γ
    exact (norm_cexp_I_mul_real _).le
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : Q → ℂ)) (r := 1)) hv
  have hc : CauchySeq (v ∘ φ) := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc η hη
  have hd := hN (N + 1) (by omega) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨(φ (N + 1) - φ N) * M, ?_, ?_⟩
  · have : 1 ≤ φ (N + 1) - φ N := by omega
    calc N0 ≤ M := by omega
      _ = 1 * M := (one_mul M).symm
      _ ≤ (φ (N + 1) - φ N) * M := Nat.mul_le_mul_right M this
  · intro γ hγ
    have hcomp := (dist_pi_lt_iff hη).mp hd ⟨γ, hγ⟩
    simp only [Function.comp_apply, v] at hcomp
    rw [Complex.dist_eq] at hcomp
    -- factor out the unimodular number `exp (i γ φ N M)`
    have hsplit : cexp (I * ((γ * (φ (N + 1) * M : ℕ) : ℝ) : ℂ)) =
        cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have h1 : ((φ (N + 1) * M : ℕ) : ℂ) = (((φ (N + 1) - φ N) * M : ℕ) : ℂ) + ((φ N * M : ℕ) : ℂ) := by
        rw [← Nat.cast_add, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      push_cast at h1 ⊢
      linear_combination (I * γ) * h1
    rw [hsplit] at hcomp
    have hfac : cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) -
        cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) =
        (cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) - 1) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) := by
      ring
    rw [hfac, norm_mul, norm_cexp_I_mul_real, mul_one] at hcomp
    exact hcomp

end MertensDisproof
