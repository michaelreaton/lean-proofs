# Bounded-influence opinion dynamics: nineteen agents that approach no periodic trajectory

In the scalar synchronized bounded-influence model of Hegarty, Ognissanti and Wedin
(arXiv:2610.37246v1), there exists a trajectory of 19 agents with positive influence radii and
exactly four distinct opinions at every time that approaches no periodic sequence. One agent’s
opinion differs by more than 1/100 from its own p-step time shift at arbitrarily large times for
every positive integer p. This gives an affirmative answer for SBI to §3 question (3), including
under the interpretation that excludes convergence to a periodic orbit.

With rational influence radii and rational initial opinions, the same model on 19 agents admits
exact cycles of least period 34 and of least period 34n−1 for every integer n ≥ 1, with exactly
four distinct opinions at every time. In particular, the least periods are unbounded as the
rational parameters vary.

The results were verified in Lean 4.36.0 using only `propext`, `Classical.choice`, and
`Quot.sound`. We found no earlier scalar SBI construction of either result in the public sources
searched.

A paper on these results is in [paper/influence.pdf](paper/influence.pdf).

## The problem

P. Hegarty, D. Ognissanti and E. Wedin, *Non-convergence in heterogeneous Hegselmann-Krause
dynamics: The bounded influence model* (arXiv:2610.37246v1), §1: agents hold real opinions
`x_i(t)` and each has a fixed positive radius `r_i`. In the synchronized bounded-influence (SBI)
model every agent moves at once to the average of the opinions it hears, equation (1.1), and
agent `i` hears agent `j` when `|x_j(t) − x_i(t)| ≤ r_j`, equation (1.3): the radius is the
sender's, and equality counts. §3, question (3), asks: "Can a non-convergent trajectory be
non-periodic? So far, all publicized non-convergent trajectories for both SBC and SBI are
periodic."

The paper's Theorem 2.1 already gives 53-agent trajectories that converge to a periodic orbit of
period 55 without repeating exactly, so non-convergence together with failure of exact eventual
periodicity is already known. The answer here is the stronger one: a trajectory that approaches
no periodic sequence at all.
[Hegarty, Ognissanti and Wedin (arXiv:2610.37246v1)](https://arxiv.org/abs/2610.37246v1)

## What is proved here

Agents are indexed by `Fin N` instead of `1, …, n`. `nbhd r x i` is the neighbourhood (1.3),
`sbiStep r x` one application of (1.1) and `traj r u t` the state at time `t` from `x(0) = u`.

**Theorem** (`main`). There are radii `r j > 0` and initial opinions `u` for 19 agents, and an
agent `i`, such that for every `p ≥ 1` and every `m` there is `n ≥ m` with
`|x_i(n + p) − x_i(n)| > 1/100`.

**Theorem** (`combined`). One and the same configuration has exactly four distinct opinions at
every time, has the property of `main`, does not converge, is not eventually periodic, and for no
sequence `y` with a period `p ≥ 1` does `x(t) − y(t)` tend to `0`. The last three conclusions are
also stated separately (`nonConvergent`, `notEventuallyPeriodic`, `noAsymptoticPeriod`).

**Theorem** (`rational_cycle_33`, `rational_cycle_34`, `rational_cycle_family`). With rational
radii and rational initial opinions there are exact cycles on 19 agents of least period 33, 34
and `34n − 1` for every `n ≥ 1` (the case `n = 1` is the cycle of period 33), with exactly four
distinct opinions at every time.

`Restated.nineteen_agents_no_asymptotic_period` and `Restated.nineteen_agents_no_periodic_limit`
state `main` and `noAsymptoticPeriod` again with the update written out in Mathlib's own terms,
without the definitions of the project.

**What is not proved.** It is not shown that 19 agents or four opinions are necessary, or that
three opinions always converge. The aperiodic witness is not shown to have rational radii and
initial opinions, and no open set of parameters is shown to behave the same way. Nothing is
proved for the model in which the receiver's radius is used. The cycles do not show that every
least period occurs, nor that the periods shown occur for one fixed radius vector. The paper's
period-55 example already gives non-convergent SBI trajectories, so this is not the first one.

## What is known elsewhere

The paper's Theorem 2.1 gives non-convergent SBI trajectories converging to a periodic orbit of
period 55. For comparison only, that example has 53 agents in five labelled groups occupying four
distinct opinions, so the comparison with the 19 agents here is of agent counts. Etesami and
Touri give a period-10 orbit on six agents in the scalar confidence model, where the receiver's
radius is used, and later work gives prescribed least periods for receiver-radius models in
dimension at least 3. Neither of the heterogeneous update rules is formalised here for the first
time: there is earlier public proof-assistant work on heterogeneous Hegselmann–Krause dynamics.

The independent review searched arXiv, Semantic Scholar, Crossref, DataCite's Zenodo records,
GitHub issues and repositories, and the public proof trackers of agent and proof repositories on
12 December 2026. Direct Zenodo searches and GitHub code search were not reached, and some archives
were only partly scanned. No earlier scalar SBI construction of either result was found. No
priority claim is made beyond this.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[BoundedInfluence/](BoundedInfluence/) ([comparator.json](comparator.json)). A reader who wants to
know what is claimed needs to read only `Challenge.lean`. Every statement of the library's frozen
statement file `BoundedInfluenceStatement` is stated, so that each consequence can be checked
on its own as well as in `combined`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `BoundedInfluence.Statement.main` | `BoundedInfluence.main` | One agent differs from each of its time shifts by more than 1/100 infinitely often. |
| `BoundedInfluence.Statement.nonConvergent` | `BoundedInfluence.nonConvergent` | A non-convergent trajectory. |
| `BoundedInfluence.Statement.notEventuallyPeriodic` | `BoundedInfluence.notEventuallyPeriodic` | A trajectory that is not eventually periodic. |
| `BoundedInfluence.Statement.noAsymptoticPeriod` | `BoundedInfluence.noAsymptoticPeriod` | A trajectory that approaches no periodic sequence. |
| `BoundedInfluence.Statement.combined` | `BoundedInfluence.combined` | All of the above for one configuration with four opinions at every time. |
| `BoundedInfluence.Statement.rational_cycle_33` | `BoundedInfluence.rational_cycle_33` | An exact rational cycle of least period 33. |
| `BoundedInfluence.Statement.rational_cycle_34` | `BoundedInfluence.rational_cycle_34` | An exact rational cycle of least period 34. |
| `BoundedInfluence.Statement.rational_cycle_family` | `BoundedInfluence.rational_cycle_family` | Exact rational cycles of least period `34n − 1` for every `n ≥ 1`. |
| `BoundedInfluence.Restated.Statement.nineteen_agents_no_asymptotic_period` | `BoundedInfluence.Restated.nineteen_agents_no_asymptotic_period` | `main` in Mathlib's own terms. |
| `BoundedInfluence.Restated.Statement.nineteen_agents_no_periodic_limit` | `BoundedInfluence.Restated.nineteen_agents_no_periodic_limit` | `noAsymptoticPeriod` in Mathlib's own terms. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd bounded-influence
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
ten statements and their library proofs; they use `propext`, `Classical.choice` and `Quot.sound`
only. The finite certificates are checked by kernel reduction; there is no `native_decide` and no
added axiom. `lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

The 19 agents form five groups of sizes 1, 12, 3, 2 and 1, starting at `0`, `x*`, `H(x*)`, `1` and
`1` with `H(x) = (16x + 2)/17`; the two groups at `1` keep different radii. Inside a box of states
the grouped dynamics is computed exactly (`BoundedInfluenceGroup`) and lifts to the 19-agent
trajectory. One pass through the box is a block of 33 or 34 updates, and on each branch the
return to the section is an affine map; a kernel-checked certificate of 34 rows of affine guards
(`BoundedInfluenceRows`) fixes the branches on a whole interval.

*No periodic asymptote.* The witness is tuned so that the sequence of block lengths is a
rotation by `α = √2 − 1`: the `k`-th block starts at `34k − ⌊kα⌋`. Block starts are exactly the
times at which the named agent passes from a low opinion (below 0.399) to a high one (above
0.412). An eventual `p`-shift that moved that agent by at most 1/100 would preserve these passages
and shift the block index by a fixed `d ≥ 1`, which forces `dα` to be an integer, contradicting the
irrationality of `√2 − 1`.

*Rational cycles.* With the threshold equal to a rational fixed point of the return map, the system
executes `n − 1` long blocks and one short one and closes up after `34n − 1` updates. No earlier
return is possible: every subsequent block start before the return lies above the initial abscissa,
and no state inside a block other than its start has the initial ordinate. The cycles of period 33
and 34 are proved separately in `BoundedInfluenceSection`.

## How this was made

The construction was found, and the proofs written and formalised, by AI systems working under
the author's direction. The author takes responsibility for the statements, the proofs and how
they are described here. No human specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
