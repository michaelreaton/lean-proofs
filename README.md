# Lean proofs

Machine-checked proofs in Lean 4 with Mathlib, one self-contained project per result. Each
project states its theorems in a short file `Challenge.lean` that imports Mathlib only, proves
them in `Solution.lean` from a library in the same directory, and says in its README what is
proved, what is not, and what is known elsewhere.

| Project | Result | Status |
|---|---|---|
| [block-stacking](block-stacking/) | In the scalar model of Jung's shield architecture, no loaded spine attaining the loaded-spine bound can carry all its counterweights in one tower on a shield for any N ≥ 52; the corresponding thresholds are 36 for the first two shields and 22 for the first shield. Lean verifies the scalar exclusion; the derivation of the scalar conditions from the architecture is given separately in writing. | New result as far as found: no earlier exclusion for every N above 51 in this architecture was found in the sources searched. Nothing is claimed about other architectures or stacks below the bound, and Paterson and Zwick's Conjecture 3.9 is not settled. |
| [boson-bunching](boson-bunching/) | A Lean-verified counterexample to the three-set extension of Pioge, Novo and Cerf's bunching inequality (arXiv:2601.13792v1): fifteen photons in three equally populated polarization states yield a 0.3734% relative increase in the ideal two-output bunching probability, and a separate 19-photon example has strictly positive real pairwise overlaps and a 4.2506% relative increase. | No earlier three-set counterexample was found in the sources searched. The three states are distinct and pairwise non-orthogonal; four pairwise non-orthogonal states were already known to suffice. No claim is made of a minimum number of photons, of arrival delays, of an experiment or of a family of examples. |
| [bounded-influence](bounded-influence/) | In the scalar synchronized bounded-influence model of Hegarty, Ognissanti and Wedin (arXiv:2610.37246v1), there exists a trajectory of 19 agents with positive influence radii and exactly four distinct opinions at every time that approaches no periodic sequence; with rational radii and initial opinions the same model on 19 agents admits exact cycles of least period 34 and of least period 34n−1 for every integer n ≥ 1. | An affirmative answer for SBI to §3 question (3) of the source, including under the interpretation that excludes convergence to a periodic orbit; the source's own period-55 example is already non-convergent. No earlier scalar SBI construction of either result was found in the public sources searched. |
| [disk-covering](disk-covering/) | There are 42 rational points that cannot be covered by any family of closed unit disks with pairwise disjoint interiors, even with tangencies allowed; for the open-disk problem of Bundo and Nakai (arXiv:2612.13642v1) the bounds are 12 ≤ σ ≤ 41, improving their upper bound of 42. | New result as far as found: no earlier upper bound of 41 or less was found in the sources searched. The lower bound 12 is Bundo and Nakai's. No claim is made that 41 is sharp, and the exact-covering problem is not addressed. |
| [feigenbaum](feigenbaum/) | We formalised in Lean 4 the existence and hyperbolicity of Lanford’s Feigenbaum period-doubling fixed point on the normalised weighted Taylor-coefficient Banach space, with rigorous enclosures for α and δ and an explicit stable power bound with rate 4/25, and the invariant splitting with the spectrum outside the closed radius-4/25 disc, which consists of exactly α² and δ. | A coefficient-space version of Lanford’s known result (1982); no new mathematics is claimed. Uniqueness, analyticity on the full disc, the negative Schwarzian, the supremum-norm spectrum and Lanford’s Theorems 4 and 5 are outside the result. No earlier proof-assistant formalisation of this exact result was found in the sources checked. |
| [figure-eight](figure-eight/) | A kernel-checked Lean 4.36.0 proof establishes the existence of a collision-free planar Newtonian choreography of three unit masses with G = 1 and period 2π, whose common curve stays uniformly within 10⁻⁷ of an explicit Fourier polynomial approximating the classical Moore–Chenciner–Montgomery figure eight. | Known mathematics (Moore; Chenciner and Montgomery; Kapela and Zgliczyński); no new mathematics is claimed. The theorem does not identify the solution with the classical orbit and states no least period, symmetry, uniqueness or stability. Earlier Lean work by others covers Lagrange’s equilateral orbit. |
| [mertens-disproof](mertens-disproof/) | We proved in Lean 4, using a kernel-checked numerical certificate, that $M(x)>1.09\sqrt{x}$ and $M(x)<-1.09\sqrt{x}$ each occur for arbitrarily large $x$, formalizing Odlyzko and te Riele’s disproof of the Mertens conjecture. | Lean 4 verifies, on its three standard axioms, that the least positive integer n with M(n)² > n is at most exp(10^238), an explicit upper bound far weaker than the published bound exp(1.96 × 10^19) of Kim and Nguyen. The value, sign, and any narrow window remain undetermined here. This project uses the two comparator configurations listed in its README. |
| [opinion-grid](opinion-grid/) | The discrete Deffuant–Weisbuch opinion chain on a finite grid, `p(t+1) = p(t)·B(p(t), ε)` with the transition matrix of J. Lorenz (arXiv:0806.1587), converges to a fixed point from every initial distribution, for every number of classes and every whole-number bound of confidence. | Proves a conjecture stated by Lorenz in 2007 and 2008. Convergence also follows by a short telescoping argument from the pairwise decrement of `Σ 2^k p_k` in Lorenz's proof of Theorem 3.4.2 of his 2007 dissertation and of Theorem 4 of his 2008 paper; the proof here uses the second moment instead and gives explicit `ℓ¹` bounds. No earlier explicit proof of the convergence was located; the search and its limits are described in the project. |
| [peres](peres/) | An explicit rational two-qutrit state, invariant under partial transposition and found by numerical optimisation of a Vértesi–Brunner-type ansatz, is entangled and undistillable (any number of copies, under all separable operations with postselection and limits, singlet fidelity ≤ 1/d), yet violates the Vértesi–Brunner Bell inequality by more than 2.65×10⁻⁴; for all sufficiently large n, product measurements on n copies win an n-fold threshold game with probability > 1 − ε, while every classical strategy with shared randomness wins with probability < ε. | A formal verification of a counterexample to the Peres conjecture, which Vértesi and Brunner disproved in 2014; the state is not theirs, and no new physics or priority is claimed. Undistillability of states with positive partial transpose was already formalised in Lean (QICLean). The amplification is qualitative. |
| [picture-hanging](picture-hanging/) | A threshold-preserving puncturing operation that answers question 6 of §8 of Verhoeff (arXiv:2605.27617v1): below the top threshold a word-independent group substitution turns k-out-of-(n + 1) solutions into k-out-of-n ones, with reduced length growing by at most a factor 1 + (2k + 1)/(n + 1) for a choice made from the input; at the top threshold no group homomorphism works. | New result as far as found in the public sources searched; one related Zenodo record has restricted files. The operation neither guarantees shortening nor preserves optimality, and Verhoeff's questions 1 and 4 are not answered. |
| [prime-support](prime-support/) | Proof of the conjecture recorded in OEIS A381803 on 13 December 2026: if n is neither squarefree nor a prime power, some residue modulo n that is not coprime to n is not the remainder of any positive integer whose prime factors all divide n; for such n, if p is prime and p² divides n, the residue n − p is missing. We classify sets of primes stable under least remainders modulo their own primes and, when they contain 2, twice their odd primes. We derive the two-prime generation criterion, classify the zero sets of A381803 and A395900, and classify the common zero set of A381803 and A381804. We also classify the divisor-closed subgroups modulo a prime that contain 2 and 3, including the exception at 23, and use this to classify prime sets stable under reduction modulo their own primes. Michael De Vlieger introduced the residue sequences and the objects they count and posed the A381803 conjecture. | New result as far as found: in the sources searched we found no earlier proof of the A381803 conjecture in full, the classification for arbitrary prime sets under these local tests, its two-prime generation corollary, or the complete individual zero sets of A381803 and A395900 and common zero set of A381803 and A381804; the conjecture was a day old. The witness is the one-prime analogue of k − rad(k) for powerful k > 4, used by Robert Leshner, Cole Dexter and bnb9001. Dexter gives the general criterion for unit quotients. Zagaynov's proof for A382438 contains the repunit equation in fixed-modulus form, A381803 gives the prime-power values, and A395900 states that its count vanishes on prime powers and on A381525. The classification of moduli combines proofs of Zagaynov (A382438) and Eureka Cooper (A396967) with the two-prime case, and no priority is claimed for it. Whether infinitely many repunit pairs exist, asymptotic counts, and estimates of A381803(n) beyond the lower bound are not claimed. For one prime modulus, the classification of divisor-closed subgroups containing 2 and 3 with its exception at 23, and the classification of prime sets stable at their own primes, are new as far as found; the statement for −1 has an elementary least-nonmember proof and the quadratic case is classical. Craig J. Beisel's A351899 and Cole Dexter's containment note treat a related two-generator case. A general classification of proper divisor-closed subgroups at prime moduli is not claimed. |
| [ramsey](ramsey/) | The colouring of ℝⁿ that is red exactly when ⌊14‖x‖²⌋ mod 65 lies in {0, …, 13} contains no red unit 3-term progression and no blue 21-term progression of spacing √3/2, which settles the case α² = 3/4 left open in Leung–Yip, arXiv:2611.12360v1. | The colouring lies in the spherical colourings of Currier, Moore and Yip, with both conditions of Leung and Yip holding with equality. No other treatment of the four exceptions was found; the search and its limits are described in the project. |
| [rooms](rooms/) | For every n ≥ 1, the least number of sides of a hole-free lattice room on the de Winter–Tokarsky tiling with exactly n sources is 12n; with no bound on the number of posts and at least two sources it is 10; and in the combinatorial tile model the finite trees that are graphs of assemblies are exactly the induced subgraphs of the square grid. | Answers question 2 and the side-count part of question 3 of de Winter and Tokarsky (arXiv:2611.13226v1, §10); graphs containing unit squares remain only partially classified, and no assertion about light rays is formalised. No earlier answer was found; the search and its limits are described in the project. |
| [selkov-runaway](selkov-runaway/) | The five-variable Selkov model of glycolysis has solutions whose substrate concentration grows without bound, whenever the rate constants and the total enzyme are positive, the cooperativity `γ` is a whole number at least 2, and `k₁v₁ < k₋₃(k₋₁ + k₂)`. | A conditional affirmative answer, under the sufficient condition stated, to a question stated as open by Brechmann and Rendall (J. Math. Biol. 82 (2021)), who proved unbounded solutions for the two-variable reductions. No earlier proof of these five-variable results was located; the search and its limits are described in the project. |
| [sixcell](sixcell/) | Among 120-point subsets of the unit sphere in ℝ⁴, the vertices of the regular 600-cell minimise the energy of every completely monotonic potential of squared distance, and for strictly completely monotonic potentials they are the unique minimiser up to orthogonal transformations. | The 600-cell case of the universal optimality theorem of Cohn and Kumar (2007); a formalisation of known mathematics, and no new mathematics is claimed. |

## Checking a project

Requires [elan](https://github.com/leanprover/elan). Each project pins its own toolchain and
Mathlib version.

```sh
cd opinion-grid         # or the directory of any other project
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
```

The last command asks Lean which axioms each theorem listed in the project's `Axioms.lean`
depends on (the list contains every theorem stated in a comparator configuration) and fails
unless they are among `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean's
classical mathematics. A successful check prints one `AXIOMS <name>:` line per listed theorem,
in order, each followed by the axioms that theorem uses (separated by spaces; none for a theorem
that uses no axiom), and then an `OK:` summary. It is a quick reading of a project you have built yourself; it runs
inside the project and is not a defence against a project made to deceive it. The only `sorry` in
the repository are the statements in the `Challenge.lean` files, which are proved in the
`Solution.lean` files; there is no `native_decide` and no added axiom.

Lean's comparator is the check to rely on. In a sandbox it rebuilds `Challenge` and `Solution`,
checks that each stated theorem, and every declaration its statement uses, is the same in both,
and has the kernel check the proofs again:

```sh
lake comparator --config comparator.json
```

It needs `bwrap`. Every project except `mertens-disproof` has this one configuration.
`mertens-disproof` has two, `comparator-disproof.json` and `comparator-located-bound.json`.
Its README records about 44 minutes for `lake build` on 64 logical CPUs and gives the
comparator timings. The recorded full check of `block-stacking` took about 92 minutes,
including the build and comparator. The recorded `figure-eight` build and checks peaked
at about 102 GiB, and a run under a 64 GiB limit ran out of memory during the build.

## How this was made

The proofs were found and formalised with AI systems working under the author's direction, and
are checked by the Lean kernel. The author takes responsibility for the statements, the proofs and
how they are described here. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](LICENSE). The papers in the `paper/` directories are
released under CC BY 4.0.

To cite this work, use [CITATION.cff](CITATION.cff). Each project records its provenance, sources
and the role of AI systems in its own `formalization.yaml`.
