import Mathlib

/-!
# Bounded-influence opinion dynamics: nineteen agents that approach no periodic trajectory

P. Hegarty, D. Ognissanti, E. Wedin, *Non-convergence in heterogeneous Hegselmann-Krause
dynamics: The bounded influence model*, arXiv:2610.37246v1.  Agents `0, …, N − 1` hold real
opinions and have positive radii `r j`.  In the synchronized bounded-influence (SBI) model,
equations (1.1) and (1.3), each agent moves to the average of the opinions of its neighbourhood
`nbhd r x i`, the agents `j` with `|x j − x i| ≤ r j` (the sender's radius, inclusive; agent `i`
always belongs to it).  `sbiStep r x` is one update and `traj r u t` the state at time `t` from
`x(0) = u`.  Question (3) of §3 asks whether a non-convergent trajectory can be non-periodic.

`MainStatement` and its consequences are stated for 19 agents, `CombinedStatement` for a single
configuration with all of them and exactly four distinct opinions at every time, and
`RationalCycleStatement P` asks for an exact cycle of least period `P` with rational radii and
initial opinions.  The two theorems in `Restated` state the main results again with the update
written out in Mathlib's own terms.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace BoundedInfluence

open Finset Filter Topology in
variable {N : ℕ} in
/-- The influence neighbourhood (1.3) of agent `i` in state `x`:
all `j` with `|x j - x i| ≤ r j` (sender's radius, inclusive). -/
noncomputable def nbhd (r x : Fin N → ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => |x j - x i| ≤ r j)

open Finset Filter Topology in
variable {N : ℕ} in
/-- One synchronized SBI update, equation (1.1) with neighbourhoods (1.3). -/
noncomputable def sbiStep (r x : Fin N → ℝ) : Fin N → ℝ := fun i =>
  (1 / ((nbhd r x i).card : ℝ)) * ∑ j ∈ nbhd r x i, x j

open Finset Filter Topology in
variable {N : ℕ} in
/-- The SBI trajectory: `traj r u t` is the opinion vector at time `t` when `x(0) = u`. -/
noncomputable def traj (r u : Fin N → ℝ) (t : ℕ) : Fin N → ℝ :=
  (sbiStep r)^[t] u

open Finset Filter Topology in
variable {N : ℕ} in
/-- **Main theorem (strong answer to question (3)).** There are 19 agents with positive radii and
initial opinions such that one agent `i` satisfies: for every `p ≥ 1` and every `m` there is
`n ≥ m` with `|x_i(n + p) − x_i(n)| > 1/100`. -/
def MainStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ∃ i : Fin 19, ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      1 / 100 < |traj r u (n + p) i - traj r u n i|

open Finset Filter Topology in
variable {N : ℕ} in
/-- Corollary: a non-convergent SBI trajectory on 19 agents. -/
def NonConvergentStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ¬ ∃ L : Fin 19 → ℝ, Tendsto (traj r u) atTop (𝓝 L)

open Finset Filter Topology in
variable {N : ℕ} in
/-- Corollary: an SBI trajectory on 19 agents that is not eventually periodic. -/
def NotEventuallyPeriodicStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ¬ ∃ p : ℕ, 1 ≤ p ∧ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → traj r u (n + p) = traj r u n

open Finset Filter Topology in
variable {N : ℕ} in
/-- Corollary: an SBI trajectory on 19 agents that approaches no periodic sequence:
for no `y` with a period `p ≥ 1` does `x(t) − y(t)` tend to `0`. -/
def NoAsymptoticPeriodStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ∀ y : ℕ → Fin 19 → ℝ, (∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) →
      ¬ Tendsto (fun n => traj r u n - y n) atTop (𝓝 0)

open Finset Filter Topology in
variable {N : ℕ} in
/-- All of the above for one and the same configuration, which moreover holds exactly four
distinct opinions at every time. -/
def CombinedStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    (∀ t : ℕ, (Finset.univ.image (traj r u t)).card = 4) ∧
    (∃ i : Fin 19, ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      1 / 100 < |traj r u (n + p) i - traj r u n i|) ∧
    (¬ ∃ L : Fin 19 → ℝ, Tendsto (traj r u) atTop (𝓝 L)) ∧
    (¬ ∃ p : ℕ, 1 ≤ p ∧ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → traj r u (n + p) = traj r u n) ∧
    (∀ y : ℕ → Fin 19 → ℝ, (∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) →
      ¬ Tendsto (fun n => traj r u n - y n) atTop (𝓝 0))

open Finset Filter Topology in
variable {N : ℕ} in
/-- Finite statement: an exact SBI cycle of least period `P` on 19 agents, with rational radii and
rational initial opinions, holding exactly four distinct opinions at every time. -/
def RationalCycleStatement (P : ℕ) : Prop :=
  ∃ r u : Fin 19 → ℚ, (∀ j, 0 < r j) ∧
    Function.minimalPeriod (sbiStep (fun j => (r j : ℝ))) (fun j => (u j : ℝ)) = P ∧
    ∀ t : ℕ, (Finset.univ.image (traj (fun j => (r j : ℝ)) (fun j => (u j : ℝ)) t)).card = 4

end BoundedInfluence

namespace BoundedInfluence.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Filter Topology Finset in
/-- **Main theorem.**  There are 19 agents with positive radii and initial opinions such
that one agent's opinion differs by more than `1/100` from its own `p`-step time shift
at arbitrarily large times, for every `p ≥ 1`. -/
theorem main : MainStatement := by
  sorry

open Filter Topology Finset in
/-- A non-convergent SBI trajectory on 19 agents. -/
theorem nonConvergent : NonConvergentStatement := by
  sorry

open Filter Topology Finset in
/-- An SBI trajectory on 19 agents that is not eventually periodic. -/
theorem notEventuallyPeriodic : NotEventuallyPeriodicStatement := by
  sorry

open Filter Topology Finset in
/-- An SBI trajectory on 19 agents that approaches no periodic sequence. -/
theorem noAsymptoticPeriod : NoAsymptoticPeriodStatement := by
  sorry

open Filter Topology Finset in
/-- **One configuration for all of the above**, with exactly four distinct opinions at
every time. -/
theorem combined : CombinedStatement := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Finset in
variable {T x₀ : ℝ} in
/-- **An exact cycle of least period 33** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_33 : RationalCycleStatement 33 := by
  sorry

open Finset in
variable {T x₀ : ℝ} in
/-- **An exact cycle of least period 34** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_34 : RationalCycleStatement 34 := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Finset in
/-- **Least periods `34 n − 1` for every `n ≥ 1`.** -/
theorem rational_cycle_family (n : ℕ) (hn : 1 ≤ n) : RationalCycleStatement (34 * n - 1) := by
  sorry

end BoundedInfluence.Statement

namespace BoundedInfluence.Restated.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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
                  ∑ j ∈ Finset.univ.filter (fun j => |x j - x k| ≤ r j), x j)^[n] u) i| := by
  sorry

/-- The same configuration approaches no periodic sequence: for every `y : ℕ → Fin 19 → ℝ` with a
period `p ≥ 1`, `x(t) − y(t)` does not tend to `0`. -/
theorem nineteen_agents_no_periodic_limit :
    ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
      ∀ y : ℕ → Fin 19 → ℝ, (∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) →
        ¬ Filter.Tendsto
          (fun t => ((fun x : Fin 19 → ℝ => fun k : Fin 19 =>
                (1 / ((Finset.univ.filter (fun j => |x j - x k| ≤ r j)).card : ℝ)) *
                  ∑ j ∈ Finset.univ.filter (fun j => |x j - x k| ≤ r j), x j)^[t] u) - y t)
          Filter.atTop (nhds 0) := by
  sorry

end BoundedInfluence.Restated.Statement
