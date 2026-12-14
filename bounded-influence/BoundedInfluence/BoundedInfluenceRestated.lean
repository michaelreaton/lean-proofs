import BoundedInfluence.BoundedInfluenceMain

/-!
# The main theorem restated from scratch

The synchronized bounded-influence update of arXiv:2610.37246, (1.1) with (1.3), is written out
inline with Mathlib notions only (`Finset.filter`, `Finset.card`, `Finset.sum`, `Nat.iterate`),
and both statements are proved from `BoundedInfluenceMain`.
-/

namespace BoundedInfluence.Restated

/-- There are 19 agents with positive radii `r` and initial opinions `u` such that, for the SBI
trajectory `x(t) = step^[t] u`, agent `i` has `|x_i(n + p) − x_i(n)| > 1/100` for some `n ≥ m`,
for every period `p ≥ 1` and every `m`. -/
theorem nineteen_agents_no_asymptotic_period :
    ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧ ∃ i : Fin 19,
      ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
        1 / 100 <
          |((fun x : Fin 19 → ℝ => fun k : Fin 19 =>
                (1 / ((Finset.univ.filter (fun j => |x j - x k| ≤ r j)).card : ℝ)) *
                  ∑ j ∈ Finset.univ.filter (fun j => |x j - x k| ≤ r j), x j)^[n + p] u) i -
            ((fun x : Fin 19 → ℝ => fun k : Fin 19 =>
                (1 / ((Finset.univ.filter (fun j => |x j - x k| ≤ r j)).card : ℝ)) *
                  ∑ j ∈ Finset.univ.filter (fun j => |x j - x k| ≤ r j), x j)^[n] u) i| :=
  main

/-- The same configuration approaches no periodic sequence: for every `y : ℕ → Fin 19 → ℝ` with a
period `p ≥ 1`, `x(t) − y(t)` does not tend to `0`. -/
theorem nineteen_agents_no_periodic_limit :
    ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
      ∀ y : ℕ → Fin 19 → ℝ, (∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) →
        ¬ Filter.Tendsto
          (fun t => ((fun x : Fin 19 → ℝ => fun k : Fin 19 =>
                (1 / ((Finset.univ.filter (fun j => |x j - x k| ≤ r j)).card : ℝ)) *
                  ∑ j ∈ Finset.univ.filter (fun j => |x j - x k| ≤ r j), x j)^[t] u) - y t)
          Filter.atTop (nhds 0) :=
  noAsymptoticPeriod

end BoundedInfluence.Restated
