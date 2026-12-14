# A bound-entangled two-qutrit state that violates a Bell inequality

We give a Lean 4 proof, on the standard axioms, that an explicit rational two-qutrit state,
invariant under partial transposition and found by numerical optimisation of a Vértesi–Brunner-type
ansatz, is entangled and undistillable (any number of copies, under all separable operations with
postselection and limits, singlet fidelity ≤ 1/d), yet violates the Vértesi–Brunner Bell
inequality by more than 2.65×10⁻⁴. This is a formal verification of a counterexample to the Peres
conjecture. For the same state we also prove that, for all sufficiently large n, product
measurements on n copies win an n-fold threshold game with probability > 1 − ε, while every
classical strategy with shared randomness wins with probability < ε.

A paper on these results is in [paper/peres.pdf](paper/peres.pdf).

## The problem

A. Peres (*All the Bell inequalities*, Found. Phys. 29 (1999), 589–614, §§4–5) suggested that
states with positive partial transpose admit a local description. T. Vértesi and N. Brunner,
*Disproving the Peres conjecture by showing Bell nonlocality from bound entanglement*, Nat.
Commun. 5 (2014), 5297, gave a two-qutrit state, invariant under partial transposition, that
violates their Bell inequality (4).
[Vértesi and Brunner (arXiv:1405.4502)](https://arxiv.org/abs/1405.4502)

## What is proved here

Alice has three binary tests `A x`, Bob a three-outcome measurement `B` and a binary test `Y`, all
on `ℂ³`. `experiment A B Y ρ` keeps the ten probabilities that enter inequality (4); `score` is
(4) after eliminating Alice's marginal and interchanging Alice's first two settings, which agrees with
(4) on no-signalling behaviours, and local and quantum behaviours are no-signalling. `Local` is
the closed convex hull of all product responses projected to these ten coordinates, so `¬ Local`
says the statistics have no local hidden-variable model.

**Theorem** (`peres_counterexample`). There are a density matrix `ρ` on `ℂ³ ⊗ ℂ³` with
`pt ρ = ρ`, and tests `A`, `B`, `Y`, such that `score (experiment A B Y ρ) > 265264339939/10¹⁵`;
hence the statistics are not local and `ρ` is not separable. Moreover, for every number `n` of
copies and every `d > 0`, every matrix `σ` obtained from `ρ^{⊗n}` by separable operations
(products of local Kraus operators, any shapes, finite sums, so postselection and classical
branching are included) and every limit of such matrices has overlap with the maximally entangled
state of local dimension `d` at most `trace σ / d`.

**Theorem** (`amplified_peres`). For the same state and every `ε > 0` there is `N` such that for
every `n ≥ N` every classical strategy with shared randomness wins the `n`-fold threshold game
with probability `< ε`, while product measurements on `ρ^{⊗n}` win it with probability `> 1 − ε`.
In each round Alice is asked one of three questions and Bob one of two; the payoffs are 1, −2, −3
or 0, and the players win when the total payoff is at least `n/10⁴`. Each answer may depend on
the player's whole question string.

`witness_guessing_bound` is a separate remark about the same witness: a single-round bound on an
adversary's guess of Bob's binary outcome, for any split of the statistics into two
subnormalised behaviours satisfying the necessary no-signalling conditions `NS`.

**What is not proved.** The state is not the state of Vértesi and Brunner: it is a rational
state from an ansatz of their type, optimised numerically again, with a slightly larger violation
(about 2.6526×10⁻⁴ against their 2.6314×10⁻⁴). The amplification is qualitative: the threshold
`N` in the proof grows like `(2/ε)^(10⁹)`, and no quantitative bound is claimed. The guessing bound
is `1 − 1.326×10⁻⁴ ≈ 0.999867`, where always guessing "no" already reaches about 0.998439; it
certifies about 2×10⁻⁴ bits in a coarse single-round relaxation and is not a device-independent
randomness result.

## What is known elsewhere

This is a formalisation of known mathematics; no new physics and no priority are claimed. The
counterexample to the Peres conjecture is due to Vértesi and Brunner (2014). Undistillability of
states with positive partial transpose is the argument of M. Horodecki, P. Horodecki and
R. Horodecki (Phys. Rev. Lett. 80 (1998), 5239–5242), and it has already been formalised in
Lean: QICLean proves that PPT density matrices are undistillable
(`isFiniteCopyUndistillable_of_partialTransposeFst_posSemidef`,
`not_isOperationallyDistillable_isBipartiteLOCCClosure_of_isPPT`). The formulation here (the cone
of separable Kraus operations with postselection, its closure, every local dimension `d`) is
independent and somewhat more general in form, but the fact is not new.
[QICLean](https://github.com/LionSR/QICLean)

Searches of arXiv, Zenodo and GitHub (repositories, issues and pull requests) for the independent
review found no earlier machine-checked proof of a Bell violation by a state with positive partial
transpose and no formal amplification. Semantic Scholar and OpenAlex citation lists, the Lean
Zulip archive and GitHub code search were not reached.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [Peres/](Peres/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `Peres.Statement.peres_counterexample` | `Peres.peres_counterexample` | The first theorem above. |
| `Peres.Statement.witness_guessing_bound` | `Peres.witness_guessing_bound` | The weak single-round guessing bound. |
| `Peres.Statement.amplified_peres` | `Peres.amplified_peres` | The threshold game. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd peres
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
three statements and their library proofs; they use `propext`, `Classical.choice` and
`Quot.sound` only. The identities of the rational witness and the strict lower bound on its score
are checked by `decide +kernel` over the rationals; there is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

The state is `R = V · diag(w) · Vᵀ` for an explicit rational 9 × 4 matrix `V` and nonnegative
weights `w`, so it is positive semidefinite by construction; the kernel checks over ℚ that its
trace is one, that it is invariant under partial transposition on all 81 index quadruples, that
Alice's and Bob's operators are projectors with Bob's summing to the identity, and that the score
exceeds `265264339939/10¹⁵`. A ring-homomorphism cast carries these facts to the complex Born rule.
Every product response satisfies `score ≤ 0`, which passes to the closed convex hull, so the
statistics are not local; separable states give local statistics, so `ρ` is entangled.

Separable operations preserve positivity of the partial transpose on any number of copies, and a
matrix with positive partial transpose has overlap at most `trace / d` with the maximally entangled
state; the bound passes to limits. For the game, Chebyshev's inequality bounds the failure
probability of the product strategy. For a classical strategy with winning probability `p`,
Jensen's inequality bounds `p^k`, `k = 10⁹`, by the probability that one string of Alice's answers
wins against `k` independent question strings of Bob at once; replacing those answers coordinate by
coordinate by the best response to those `k` strings makes the coordinates independent, and two
second-moment bounds give `n² p^k ≤ 10 n k²`, so `p < ε` for large `n`.

## How this was made

The rational parameters were found by numerical optimisation, and the proofs written and
formalised, by AI systems working under the author's direction; the proofs are checked by the Lean
kernel. The author takes responsibility for the statements, the proofs and how they are described
here. No human specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
