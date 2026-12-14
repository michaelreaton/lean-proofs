import Mathlib

/-!
# Bounded-influence opinion dynamics: nineteen agents that approach no periodic trajectory

Frozen statement file. It holds the model and the statements only; proofs are elsewhere
(`BoundedInfluence*.lean`).

## Source and model

P. Hegarty, D. Ognissanti, E. Wedin, *Non-convergence in heterogeneous Hegselmann-Krause
dynamics: The bounded influence model*, arXiv:2610.37246v1 [math.DS], 27 Oct 2026.

§1, p. 1: agents `1, …, n` hold real opinions `x_i(0)`, and each agent `i` has "a fixed positive
real number `r_i`". The synchronized update is equation (1.1),

    x_i(t + 1) = (1 / |N_i(t)|) · ∑_{j ∈ N_i(t)} x_j(t),

and in the synchronized bounded influence (SBI) model the neighbourhood is equation (1.3),

    N_i(t) = {j : |x_j(t) − x_i(t)| ≤ r_j}.

Checked against (1.3):
* the radius is the **sender's** `r_j` (the confidence model SBC, equation (1.2), uses `r_i`);
* the inequality is **inclusive** (`≤`);
* agent `i` itself always belongs to `N_i(t)`, because `|x_i − x_i| = 0 ≤ r_i`; no separate
  self term is added and none is needed, so `|N_i(t)| ≥ 1`.

Here agents are indexed by `Fin N` (`0, …, N − 1`) instead of `1, …, n`; nothing else changes.
`sbiStep r x` is one application of (1.1) with (1.3), and `traj r u t` is the state at time `t`
from `x(0) = u`.

## The question

§3, p. 6, question (3): "Can a non-convergent trajectory be non-periodic? So far, all
publicized non-convergent trajectories for both SBC and SBI are periodic."

The paper's own Theorem 2.1 (§2) already gives trajectories `x_s` that converge to a periodic
orbit `x_{s*}` of period 55 with `‖x_s(t) − x_{s*}(t)‖_∞ → 0` but that need not repeat exactly.
So "not eventually periodic" alone is a weak answer. The answer proved here is the strong one,
`MainStatement`: one agent's opinion keeps differing from each of its own time-shifts by more
than `1/100`, infinitely often. Its consequences are stated separately below with the same
witnesses: no convergence, no eventual periodicity, and no periodic sequence `y` with
`x(t) − y(t) → 0` (`NoAsymptoticPeriodStatement`; this is the reading under which question (3)
is not already answered by Theorem 2.1). The rational cycles of least period 33 and 34 on 19
agents are separate, finite statements; for comparison only, the paper's example (Table 1,
Theorem 2.1) has 53 agents and period 55. Its five labelled groups occupy four distinct opinions
(Table 1 gives the two right-hand groups the same opinion), so the comparison is of agent counts,
not of opinions. No minimality is claimed.
-/

namespace BoundedInfluence

open Finset Filter Topology

variable {N : ℕ}

/-- The influence neighbourhood (1.3) of agent `i` in state `x`:
all `j` with `|x j - x i| ≤ r j` (sender's radius, inclusive). -/
noncomputable def nbhd (r x : Fin N → ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => |x j - x i| ≤ r j)

/-- One synchronized SBI update, equation (1.1) with neighbourhoods (1.3). -/
noncomputable def sbiStep (r x : Fin N → ℝ) : Fin N → ℝ := fun i =>
  (1 / ((nbhd r x i).card : ℝ)) * ∑ j ∈ nbhd r x i, x j

/-- The SBI trajectory: `traj r u t` is the opinion vector at time `t` when `x(0) = u`. -/
noncomputable def traj (r u : Fin N → ℝ) (t : ℕ) : Fin N → ℝ :=
  (sbiStep r)^[t] u

/-- **Main theorem (strong answer to question (3)).** There are 19 agents with positive radii and
initial opinions such that one agent `i` satisfies: for every `p ≥ 1` and every `m` there is
`n ≥ m` with `|x_i(n + p) − x_i(n)| > 1/100`. -/
def MainStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ∃ i : Fin 19, ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      1 / 100 < |traj r u (n + p) i - traj r u n i|

/-- Corollary: a non-convergent SBI trajectory on 19 agents. -/
def NonConvergentStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ¬ ∃ L : Fin 19 → ℝ, Tendsto (traj r u) atTop (𝓝 L)

/-- Corollary: an SBI trajectory on 19 agents that is not eventually periodic. -/
def NotEventuallyPeriodicStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ¬ ∃ p : ℕ, 1 ≤ p ∧ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → traj r u (n + p) = traj r u n

/-- Corollary: an SBI trajectory on 19 agents that approaches no periodic sequence:
for no `y` with a period `p ≥ 1` does `x(t) − y(t)` tend to `0`. -/
def NoAsymptoticPeriodStatement : Prop :=
  ∃ r u : Fin 19 → ℝ, (∀ j, 0 < r j) ∧
    ∀ y : ℕ → Fin 19 → ℝ, (∃ p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, y (n + p) = y n) →
      ¬ Tendsto (fun n => traj r u n - y n) atTop (𝓝 0)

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

/-- Finite statement: an exact SBI cycle of least period `P` on 19 agents, with rational radii and
rational initial opinions, holding exactly four distinct opinions at every time. -/
def RationalCycleStatement (P : ℕ) : Prop :=
  ∃ r u : Fin 19 → ℚ, (∀ j, 0 < r j) ∧
    Function.minimalPeriod (sbiStep (fun j => (r j : ℝ))) (fun j => (u j : ℝ)) = P ∧
    ∀ t : ℕ, (Finset.univ.image (traj (fun j => (r j : ℝ)) (fun j => (u j : ℝ)) t)).card = 4

end BoundedInfluence
