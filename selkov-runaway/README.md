# Runaway solutions of the five-variable Selkov model of glycolysis

Machine-checked proofs (Lean 4, Mathlib) that the five-variable mass-action model of Sel'kov for
glycolytic oscillations has solutions in which the substrate grows without bound.

A four-page paper on these results is in [paper/selkov-runaway.pdf](paper/selkov-runaway.pdf).

## The problem

Sel'kov's reaction network has five concentrations: substrate `s₁`, product `s₂`, and an enzyme
in three states, inactive `e`, active `x₁`, and active with substrate bound `x₂`. In the form
(1)–(5) of Brechmann and Rendall, *Unbounded solutions of models for glycolysis* (J. Math. Biol.
82 (2021); arXiv:2003.07140), who correct two factors in the 1968 paper, the equations are

    s₁' = v₁ − k₁ s₁ x₁ + k₋₁ x₂
    s₂' = k₂ x₂ − γ k₃ s₂^γ e + γ k₋₃ x₁ − v₂ s₂
    x₁' = −k₁ s₁ x₁ + (k₋₁ + k₂) x₂ + k₃ s₂^γ e − k₋₃ x₁
    x₂' = k₁ s₁ x₁ − (k₋₁ + k₂) x₂
    e'  = −k₃ s₂^γ e + k₋₃ x₁

with positive rate constants. The total enzyme `E = e + x₁ + x₂` is conserved.

Brechmann and Rendall proved that the two-variable models derived from this network have
unbounded solutions, and wrote in their conclusions: "The question of whether the
five-dimensional system from which the Michaelis-Menten system itself was derived has unbounded
solutions remains open."

## What is proved here

Items 1 and 2 answer the question affirmatively under a sufficient condition on the rate
constants, `k₁ v₁ < k₋₃ (k₋₁ + k₂)`. The condition holds on an open set of parameter values,
including values where the supply `v₁` is below the maximal turnover `k₂ E` (the instance of item 2
is one). When it fails, items 1 and 2 say nothing; item 3 is a separate statement about a given
solution under its own hypothesis.

1. **General rate constants** (`selkov_runaway_general`, `exists_unbounded_positive_solution`).
   Let all seven rate constants be positive, `γ ≥ 2` a whole number, `E > 0`, and

       k₁ v₁ < k₋₃ (k₋₁ + k₂).

   Then there are positive constants `θ, g, w, X` such that every initial condition with
   `s₁ > X`, `s₂, x₁, x₂ > 0`, `e + x₁ + x₂ = E`, `s₁(x₁ + x₂) − θ x₁ ≤ g` and `s₁ s₂ ≤ w` has a
   unique solution on `[0, ∞)`. It stays positive and keeps those inequalities,
   `s₁(0) + v₁t/2 ≤ s₁(t)`, so `s₁ → ∞`, and `s₂, x₁, x₂ → 0`, `e → E`.

2. **One instance with explicit numbers** (`selkov_instance_runaway_explicit`). For `γ = 2`,
   `v₁ = 1/4`, every other rate constant `1` and `E = 1`, writing `x, y, b, c, e` for
   `s₁, s₂, x₁, x₂, e`: every initial condition with `y, b, c > 0`, `e + b + c = 1`, `x ≥ 100`,
   `x²(b + c − b/(2x)) ≤ 1` and `x² y ≤ 4` has a unique solution on `[0, ∞)`; it stays in that
   region, `|x(t) − x(0) − t/4| ≤ 1/10` for all `t ≥ 0`, and `y, b, c → 0`, `e → 1`. Written in the
   four free coordinates `(x, y, b, c)`, with `e = 1 − b − c` fixed by the conservation law, these
   initial conditions contain a nonempty open subset of `ℝ⁴` (`isOpen_initialOpenSet`,
   `initialOpenSet_nonempty`). (They are not open in the five-dimensional space, where the total
   enzyme is fixed.)
   At the same rate constants the system has a positive steady state
   (`instance_steadyState`), so the unbounded solutions are not caused by the absence of an
   equilibrium.

3. **Supply above the maximal turnover** (`IsForwardSolution.tendsto_atTop_of_supply_gt`). For
   every whole number `γ`: if `k₂ ≥ 0` and `v₁ > k₂ E`, where `E = e(0) + x₁(0) + x₂(0)`, then
   `s₁(t) → ∞` along every solution on `[0, ∞)` with `x₁(t) ≥ 0` and `e(t) ≥ 0` for all `t ≥ 0`.
   This is a short remark, included for completeness.

**What is not proved.** The condition `k₁ v₁ < k₋₃ (k₋₁ + k₂)` is sufficient for the
runaway of items 1 and 2. When it fails, those two results say nothing; item 3 is a separate
statement with its own hypothesis and may still apply. The cooperativity `γ` is a
whole number `≥ 2` in items 1 and 2; item 3 holds for every whole number `γ`.

**What is known elsewhere.** Brechmann and Rendall proved that the two-variable reductions have
unbounded solutions: the basic Selkov system in *Dynamics of the Selkov oscillator* (2018,
arXiv:1803.10579) and the Michaelis–Menten system for all parameter values in the 2021 paper.
Those are different systems from the five-variable one, and the reduction does not by itself give
unbounded solutions of the full system.

Item 3 follows directly from the published equations: adding the equations for `s₁` and `x₂` gives
`(s₁ + x₂)' = v₁ − k₂ x₂`, and `x₂ ≤ E` by conservation of the enzyme and the hypotheses
`x₁ ≥ 0`, `e ≥ 0`. The steady state of item 2
is a direct calculation from the same equations, and uniqueness (`solution_unique`) is the
standard uniqueness theorem for differential equations with a locally Lipschitz right-hand side,
formalised here for this system. None of these three is claimed as a contribution.

For the conditional five-variable results (item 1, `exists_unbounded_positive_solution` and the
explicit instance of item 2), in searches made in December 2026 we found no earlier proof or
statement: we read both versions of the paper of Brechmann and Rendall, and looked by title and
abstract through the works citing it and the authors' 2018 paper in an open citation index, and
through arXiv. A further search on 11 December 2026 covered Mathlib, several public collections of
formal and machine-found proofs and the issue trackers of some of them, the Palomar registry,
Zenodo and DataCite deposits, MathOverflow and Mathematics Stack Exchange, and arXiv listings from
December 2025 to December 2026. We did not read Sel'kov's 1968 paper, the full text of most citing
papers, or subscription databases, so our confidence that the result is not in print is moderate.
The argument is a standard trapping-region argument and is not deep. It answers the question of
Brechmann and Rendall only under the sufficient condition above.

## Theorems and their Lean names

The statements of record are in one file, [Challenge.lean](Challenge.lean): the definitions and
seven theorems, with no proofs, importing Mathlib only. [Solution.lean](Solution.lean) proves
exactly those statements from the library in `SelkovRunaway/`
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

All names are in the namespace `SelkovRunaway`. The definition of a solution
([SelkovRunaway/Instance.lean](SelkovRunaway/Instance.lean)):

```lean
structure Rates where
  v₁ : ℝ
  k₁ : ℝ
  km₁ : ℝ   -- k₋₁
  k₂ : ℝ
  k₃ : ℝ
  km₃ : ℝ   -- k₋₃
  v₂ : ℝ

structure IsForwardSolution (r : Rates) (γ : ℕ) (s₁ s₂ x₁ x₂ e : ℝ → ℝ) : Prop where
  ds₁ : ∀ t, 0 ≤ t → HasDerivWithinAt s₁
    (r.v₁ - r.k₁ * s₁ t * x₁ t + r.km₁ * x₂ t) (Ici 0) t
  ds₂ : ∀ t, 0 ≤ t → HasDerivWithinAt s₂
    (r.k₂ * x₂ t - γ * r.k₃ * s₂ t ^ γ * e t + γ * r.km₃ * x₁ t - r.v₂ * s₂ t) (Ici 0) t
  dx₁ : ∀ t, 0 ≤ t → HasDerivWithinAt x₁
    (-(r.k₁ * s₁ t * x₁ t) + (r.km₁ + r.k₂) * x₂ t + r.k₃ * s₂ t ^ γ * e t - r.km₃ * x₁ t)
    (Ici 0) t
  dx₂ : ∀ t, 0 ≤ t → HasDerivWithinAt x₂
    (r.k₁ * s₁ t * x₁ t - (r.km₁ + r.k₂) * x₂ t) (Ici 0) t
  de : ∀ t, 0 ≤ t → HasDerivWithinAt e
    (-(r.k₃ * s₂ t ^ γ * e t) + r.km₃ * x₁ t) (Ici 0) t
```

That is: at every `t ≥ 0` each function has the stated derivative within `[0, ∞)`, a two-sided
derivative for `t > 0` and the right derivative at `t = 0`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `instance_runaway` | `selkov_instance_runaway_explicit` | Item 2 above, with the equations written out. |
| `instance_open_set` | `isOpen_initialOpenSet`, `initialOpenSet_nonempty` | In the coordinates `(x, y, b, c)`, with `e = 1 − b − c`, the initial conditions of item 2 contain a nonempty open subset of `ℝ⁴`. |
| `instance_steadyState` | `instance_steadyState` | `(s₁, s₂, x₁, x₂, e) = (34/3, 1/4, 3/68, 1/4, 12/17)` is a steady state of the instance with total enzyme `1`. |
| `runaway_general` | `selkov_runaway_general` | Item 1 above. |
| `exists_unbounded_positive_solution` | same name | Under the hypotheses of item 1 there is a solution with all five concentrations positive, `s₁ → ∞`, `s₂, x₁, x₂ → 0`, `e → E`. |
| `unbounded_of_supply_gt` | `IsForwardSolution.tendsto_atTop_of_supply_gt` | Item 3 above. |
| `solution_unique` | `IsForwardSolution.unique` | Two solutions on `[0, ∞)` of the same system (the same rate constants and the same `γ`) with the same five initial values agree for all `t ≥ 0`. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). The toolchain
(Lean 4.36.0) and Mathlib (v4.36.0) are pinned by `lean-toolchain` and `lake-manifest.json`.

```sh
cd selkov-runaway
lake exe cache get      # download prebuilt Mathlib (about 5 GB unpacked); avoids compiling it
lake build              # checks every proof in this project
python3 ../check_axioms.py .
```

`lake build` reports seven `sorry` warnings, all in `Challenge.lean`, which states the theorems
without proving them; `Solution.lean` and the library contain no `sorry`. The last command asks
Lean which axioms the proof of each theorem listed in `Axioms.lean` depends on (the list contains
every theorem stated in a comparator configuration). It prints one line for each,

    AXIOMS <theorem>: <the axioms its proof depends on>

followed by an `OK:` summary, and fails if any axiom appears other than `propext`, `Classical.choice` and `Quot.sound`, the
three standard axioms of Lean's classical mathematics (a proof may use fewer of them, or none).
It is a quick reading of a project you have built yourself; it runs inside the project and is not
a defence against a project made to deceive it. The check to rely on is Lean's comparator,
`lake comparator --config comparator.json`, described in the [repository README](../README.md).
Outside `Challenge.lean` there is no `sorry`, and there is no `native_decide` and no added axiom
anywhere in the project.

## How the proof goes

When there is a great deal of substrate, active enzyme is quickly bound into the complex, and
the complex releases product slowly, so little product is made; with little product the enzyme
is not switched on, and the substrate that is supplied accumulates. The proof makes this
self-reinforcing picture exact with two quantities that cannot grow past fixed levels along a
solution, `s₁(x₁ + x₂) − θ x₁` and `s₁ s₂`: for suitably chosen constants, inside the region where
both are small and `s₁` is large, each has a negative derivative whenever it is at its own upper
bound. So a solution that starts in the region never
leaves it (a barrier argument), it is bounded on every finite time interval and therefore exists
for all time, and inside the region `s₁' ≥ v₁/2`.

Existence for all time is proved from Mathlib's Picard–Lindelöf theorem by cutting the vector
field off outside a large ball and showing that the cutoff is never reached
([SelkovRunaway/OdeTrappingRegion.lean](SelkovRunaway/OdeTrappingRegion.lean)); that file and
[SelkovRunaway/Barrier.lean](SelkovRunaway/Barrier.lean) are not specific to this model.

## How this was made

The proofs were found and formalised with AI systems working under the author's direction, and
are checked by the Lean kernel. The author takes responsibility for the statements, the proofs and
how they are described here. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
