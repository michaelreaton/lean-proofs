# Three non-orthogonal sets of photons can bunch anomalously

We give a Lean-verified counterexample to the three-set extension of Pioge, Novo and Cerf's
bunching inequality. Fifteen photons in three equally populated polarization states yield a
0.3734% relative increase in the ideal two-output bunching probability. A separate 19-photon
example has strictly positive real pairwise overlaps and a 4.2506% relative increase.

We found no earlier three-set counterexample in the sources searched. The three states are
distinct and pairwise non-orthogonal; four pairwise non-orthogonal states were already known to
suffice.

A four-page paper on these results is in [paper/bunching.pdf](paper/bunching.pdf).

## The problem

L. J. Pioge, L. Novo and N. J. Cerf, *Limits of multimode bunching for boson sampling validation:
anomalous bunching induced by time delays*, Quantum Sci. Technol. (2026), arXiv:2601.13792v1. One
photon enters each of the first n inputs of an m-mode unitary interferometer U, the photon at
input x in the internal state φ_x, and the bunching event is that all photons leave through a
specified set κ of output modes. With H_xy = Σ_{k∈κ} conj(U_kx) U_ky and S_xy = ⟨φ_x, φ_y⟩, the
probability of the event is perm(H ⊙ S), their (2); with identical photons S is all ones. Their
inequality (13) is perm(H ⊙ S) ≤ perm(H). For two sets of fully indistinguishable photons they
prove that the bunching probability is nondecreasing in the modulus of the overlap
(Appendix B.2), and in §III.B.5 and §V they ask whether three non-orthogonal sets can violate
(13). [arXiv:2601.13792v1](https://arxiv.org/abs/2601.13792v1) ·
[doi:10.1088/2058-9565/aeae6a](https://doi.org/10.1088/2058-9565/aeae6a)

## What is proved here

`bunchingMatrix`, `distinguishabilityMatrix` and `bunchingProbability` are (3), (4) and (2) of
the paper, with the inner product `overlap` conjugate-linear in its first argument, and
`IsUnitVector` says that a vector of `ℂ^d` has norm one.

**Theorem** (`threeSetAnomalousBunching`). There are a 15 × 15 unitary `U`, a set `κ` of two
output modes, three unit vectors `χ 0, χ 1, χ 2` of `ℂ²` with pairwise overlap of modulus `1/2`,
and an assignment of five photons to each, such that the bunching probability of the fifteen
photons is a real number strictly larger than that of fifteen photons all in `χ 0`.

**Theorem** (`ineq13FailsForThreeSets`). For such a three-set `S`, inequality (13) fails for a
positive semidefinite `H` of the form (3).

**Theorem** (`positiveOverlapAnomalousBunching`). The same holds with nineteen photons in the
first nineteen inputs of a 20-mode interferometer and three unit states with real positive overlaps
4/5, 4/5 and 7/25, each state used (in the witness, real vectors with six, seven and six photons).

`mathlibOnly_threeSetAnomalousBunching` states the first theorem again with every definition of
the library written out in Mathlib's terms. `witness_probabilities` gives the two probabilities
of the fifteen-photon witness exactly, 13589411670045388800/57^15 and
446960524398207318005760/114^15, and `control_merged` shows that merging two of its groups (the
third state replaced by the second, the interferometer kept) lowers the probability to
274834688993166556200960/114^15, below the identical-photon value.

**What is not proved.** No claim is made of a minimum number of photons, of arrival delays or
of an experimental observation, and no family of examples growing with the number of photons is
formalised. These are theoretical probabilities for polarization states. The three-set
probability is about 6.26 × 10⁻⁸, a gain of 2.33 × 10⁻¹⁰ per ideal trial: the result concerns
which inequalities a bunching-based validation test may assume, and it is not a proposal for an
experiment. The ratios and decimal values quoted are rounded arithmetic outside Lean; the exact
probabilities are in Lean. The fifteen-photon overlaps cannot all be made positive by changing
the phases of the states, which is why the separate nineteen-photon example is given.

## What is known elsewhere

The seven-photon counterexample of Seron, Novo and Cerf, based on Drury, already uses internal
states in ℂ²; it uses seven distinct rays, including an orthogonal pair.
The closest earlier example is the tetrahedral design of §7 of an anonymous Zenodo deposit:
twelve photons in four pairwise non-orthogonal polarization states, three in each, already bunch
anomalously in two outputs, with ratio 102469/74115 ≈ 1.38; the other finite design there uses
six states, and its §8 leaves open what happens when only the internal states are restricted.
Here the number of states falls from four to three, the number the question of Pioge, Novo and
Cerf is about. A 14-photon arrival-delay example (He, Zenodo) has nine distinct Gaussian arrival
centres.
[Drury (doi:10.13001/1081-3810.3178)](https://doi.org/10.13001/1081-3810.3178)
[Seron, Novo and Cerf (arXiv:2203.01306)](https://arxiv.org/abs/2203.01306)
[Zenodo 24550760](https://doi.org/10.5281/zenodo.24550760)
[Zenodo 25026153](https://doi.org/10.5281/zenodo.25026153)

The independent review found only v1 of the source on arXiv. It searched arXiv for anomalous and
multimode bunching, permanent-on-top, Bapat–Sunder and the authors of the source, and checked the
four citing papers Semantic Scholar returned for the journal DOI and arXiv:2607.25306 and
2606.29312. Rate limits blocked Semantic Scholar's arXiv-identifier and keyword queries and
OpenAlex's list of six citations; Zenodo denied direct requests, and DataCite and OpenAIRE
supplied the records. It searched GitHub repositories and issues and GitLab projects (GitHub
code search was rate-limited) and screened 59 of 66 default-branch file trees on a list of public
repositories, five of them truncated. Two further tests were computations outside Lean: with the
seven-photon spatial matrix fixed, none of the 63,210 assignments onto triples of its own seven
rays gave a violation, and for Drury's eight-photon matrix none of the 966 three-block
restrictions of the permanent-minor quadratic form gave a positive direction. These tests leave
other choices of rays, finite perturbations and new interferometers open.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[BosonBunching/](BosonBunching/) ([comparator.json](comparator.json)). A reader who wants to know
what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `BosonBunching.Statement.threeSetAnomalousBunching` | `BosonBunching.threeSetAnomalousBunching` | Fifteen photons in three states with overlap modulus 1/2 bunch more than identical photons. |
| `BosonBunching.Statement.ineq13FailsForThreeSets` | `BosonBunching.ineq13FailsForThreeSets` | Inequality (13) fails for a three-set `S`. |
| `BosonBunching.Statement.positiveOverlapAnomalousBunching` | `BosonBunching.positiveOverlapAnomalousBunching` | Nineteen photons, overlaps 4/5, 4/5 and 7/25. |
| `BosonBunching.Statement.mathlibOnly_threeSetAnomalousBunching` | `BosonBunching.mathlibOnly_threeSetAnomalousBunching` | The first theorem in Mathlib's terms. |

`witness_probabilities` and `control_merged` concern the particular witness, whose interferometer
the library chooses with `Classical.choose`, so they are not stated in `Challenge.lean`; the
axiom check covers them.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd boson-bunching
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
four statements, their library proofs, `witness_probabilities` and `control_merged`; they use
`propext`, `Classical.choice` and `Quot.sound` only. All permanent computations use kernel
evaluation (`decide +kernel`); there is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

*The fifteen-photon witness.* Number the inputs x = 5j + r with 0 ≤ j ≤ 2 and 0 ≤ r ≤ 4, let
ω = (−1 + i√3)/2, a = (3, 2, 2, 1, 1) and b = (2, 3, 1, 2, 1). The two selected rows of U are
a_r/√57 and b_r ω^j/√57; they are orthonormal, so they extend to a unitary, whose other rows never
enter. The photon at x is in χ_j = ½(1 + ω^{2j}, 1 − ω^{2j}). Then 57H and 114(H ⊙ S) have entries
in ℤ[ω].

*The permanents in the kernel.* The division-free form of Glynn's formula,
2^n perm(A) = Σ_{δ∈{−1,1}^n} (Π δ_i) Π_j (Σ_i δ_i A_ij), is proved for any commutative ring. It is
evaluated by a recursion that adds or subtracts one row at a time, with a + bω stored as an
integer pair. After five rows there are 32 subtrees of 1,024 leaves each; `decide +kernel` checks
each subtree, and the assembly proves that the signed sum of the subtree values is 2^15 times
Mathlib's permanent.

*The nineteen-photon witness* uses Gaussian integers, 274H and 6850(H ⊙ S). Repeated columns give
repeated rows, so during the first eleven steps of the recursion equal vectors are merged by
adding their signed weights; Lean proves that merging preserves the sum and checks the 100
remaining subtrees of 256 leaves each.

## How this was made

The examples were found, and the proofs written and formalised, by AI systems working under the
author's direction. The author takes responsibility for the statements, the proofs and how they
are described here. No human specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
