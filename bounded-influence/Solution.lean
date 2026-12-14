import BoundedInfluence

/-!
# Bounded-influence opinion dynamics: nineteen agents that approach no periodic trajectory: proofs

Each theorem of `Challenge` is proved here from the library `BoundedInfluence`, which makes the same
definitions and develops the proofs.
-/

namespace BoundedInfluence.Statement

open Filter Topology Finset in
/-- **Main theorem.**  There are 19 agents with positive radii and initial opinions such
that one agent's opinion differs by more than `1/100` from its own `p`-step time shift
at arbitrarily large times, for every `p ≥ 1`. -/
theorem main : MainStatement :=
  _root_.BoundedInfluence.main

open Filter Topology Finset in
/-- A non-convergent SBI trajectory on 19 agents. -/
theorem nonConvergent : NonConvergentStatement :=
  _root_.BoundedInfluence.nonConvergent

open Filter Topology Finset in
/-- An SBI trajectory on 19 agents that is not eventually periodic. -/
theorem notEventuallyPeriodic : NotEventuallyPeriodicStatement :=
  _root_.BoundedInfluence.notEventuallyPeriodic

open Filter Topology Finset in
/-- An SBI trajectory on 19 agents that approaches no periodic sequence. -/
theorem noAsymptoticPeriod : NoAsymptoticPeriodStatement :=
  _root_.BoundedInfluence.noAsymptoticPeriod

open Filter Topology Finset in
/-- **One configuration for all of the above**, with exactly four distinct opinions at
every time. -/
theorem combined : CombinedStatement :=
  _root_.BoundedInfluence.combined

open Finset Aff in
variable {T x₀ : ℝ} in
/-- **An exact cycle of least period 33** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_33 : RationalCycleStatement 33 :=
  _root_.BoundedInfluence.rational_cycle_33

open Finset Aff in
variable {T x₀ : ℝ} in
/-- **An exact cycle of least period 34** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_34 : RationalCycleStatement 34 :=
  _root_.BoundedInfluence.rational_cycle_34

open Finset Aff in
/-- **Least periods `34 n − 1` for every `n ≥ 1`.** -/
theorem rational_cycle_family (n : ℕ) (hn : 1 ≤ n) : RationalCycleStatement (34 * n - 1) :=
  _root_.BoundedInfluence.rational_cycle_family n hn

end BoundedInfluence.Statement

namespace BoundedInfluence.Restated.Statement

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
  _root_.BoundedInfluence.Restated.nineteen_agents_no_asymptotic_period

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
  _root_.BoundedInfluence.Restated.nineteen_agents_no_periodic_limit

end BoundedInfluence.Restated.Statement
