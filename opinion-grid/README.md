# Convergence of the discrete Deffuant–Weisbuch opinion chain

A machine-checked proof (Lean 4, Mathlib) of a conjecture of Jan Lorenz: the density-based
Deffuant–Weisbuch model of opinion dynamics on a finite grid of opinions converges to a fixed
point from every initial distribution. The proof bounds the total distance travelled using the
second moment; it is closely related to a calculation Lorenz already made, from which convergence
also follows by a short argument (see "What is known elsewhere" below).

A four-page paper on this proof is in [paper/opinion-grid.pdf](paper/opinion-grid.pdf).

## The problem

A large population is spread over `n` opinion classes `1, …, n`; `p_k` is the fraction holding
opinion `k`. People meet in random pairs. Two people whose opinions differ by at most `ε` classes
(the *bound of confidence*, a whole number) both move to the midpoint of their opinions; when the
midpoint falls between two classes, half of the moving mass goes to each of the two neighbouring
classes. Pairs further apart than `ε` do not interact. A pair at distance `0` does not move, and
for a pair at distance `1` the two half-flows are opposite and cancel, so neither changes the
distribution.

In *Fixed points in models of continuous opinion dynamics under bounded confidence*
(arXiv:0806.1587, 2008), §3.2, Lorenz writes one round of this process as an *interactive Markov
chain*

    p(t + 1) = p(t) · B(p(t), ε),

where `B = B^DW(p, ε)` is a transition matrix that depends on the current distribution: for
`i ≠ j`,

    B_ij = π^i_{2j−i−1} / 2 + π^i_{2j−i} + π^i_{2j−i+1} / 2,      B_ii = 1 − Σ_{j≠i} B_ij,

with `π^i_m = p_m` if `|i − m| ≤ ε` and `0` otherwise (and `p_m = 0` when `m` is not a class). His
equation (7) writes the same round as `p(t + 1) = p(t) + Δp(t)`. He characterises the fixed
points, proves that the chain has no periodic orbit other than a fixed point, and states at the
end of §3.3.1:

> **Conjecture.** For every `p(0) ∈ △^{n−1} ⊂ ℝ^n` the interactive DW Markov chain `(p(t))`
> converges to a fixed point.

The same conjecture is Conjecture 3.4.3 of his dissertation (*Repeated Averaging and Bounded
Confidence*, Universität Bremen, 2007), which lists proving or disproving it among its open
problems.

## What is proved here

For every number of classes `n`, every whole-number bound of confidence `ε ≥ 0` and every initial
distribution:

1. **The conjecture** (`deffuantWeisbuch_matrix_chain_converges`). The chain
   `p(t + 1) = p(t) · B^DW(p(t), ε)`, with the matrix defined entry by entry as in the paper,
   converges; the limit is again a distribution and is a fixed point of the chain.
2. **The matrix chain is equation (7)** (`sum_mul_transitionMatrix`, `matrixStep_eq_step`). The
   paper says equation (7) follows from the matrix "by simply calculating"; here that calculation
   is checked, for every real vector `p`. The convergence statement is also given for the chain
   of equation (7) (`deffuantWeisbuch_converges`).
3. **The fixed points** (`step_eq_self_iff`): a distribution is a fixed point exactly when no two
   occupied classes are at distance `2, …, ε`. This is Theorem 3 of the paper, proved again.
4. **Distance to the limit** (`sum_abs_step_sub_le`, `sum_abs_limit_sub_iterate_le`). With the
   second moment `E(p) = Σ k² p_k`, one round moves the distribution by at most
   `2 (E(p) − E(p'))` in `ℓ¹`, and at every time the `ℓ¹` distance to the limit `q` is at most
   `2 (E(p(t)) − E(q))`.

The library also shows that the chain is a quadratic stochastic operator in which every
trajectory converges (`qso_op_eq_step`, `qso_regular`).

**What is not proved.** Nothing is said about which fixed point is reached, or how fast. The model
is the midpoint rule with fair rounding, exactly as in the paper; the more general rule in which
each person moves only a fraction `μ < 1/2` of the way is not treated. The paper's second model,
the Hegselmann–Krause chain, is not treated. Nothing is
said about finite populations, networks or noise.

**What is known elsewhere, and how new this is.** Lorenz's own proof of Theorem 4 of the 2008
paper (the chain has no periodic orbits other than fixed points), which is also the proof of
Theorem 3.4.2 of his 2007 dissertation, already contains the key step. It shows that one round changes
`L(p) = Σ_k 2^k p_k` by a sum, over the interacting pairs of classes `i, j` at distance `2, …, ε`,
of `p_i p_j` times a strictly negative number that depends only on `i` and `j`. There are finitely
many such pairs, so these numbers are bounded away from zero, and by equation (7) the same round
moves the distribution in `ℓ¹` by at most a fixed multiple of the decrease of `L`. Summing over the
rounds, the decreases telescope, so the total distance travelled is finite, and convergence to a
fixed point follows as in "How the proof goes" below. Lorenz did not draw this conclusion: he states
convergence as a conjecture directly after that proof. We credit the decrement identity to him. The
proof here uses the second moment `Σ k² p_k` in place of `Σ 2^k p_k`, which gives the explicit
constant `2` in the movement and distance-to-limit bounds of item 4; we found no earlier statement
of those explicit bounds. A monotone second moment is the usual tool for the continuous-opinion form
of this model (Ben-Naim, Krapivsky and Redner, Physica D 183 (2003), whose discrete example uses an
exponential weight instead), and Bertotti (J. Differential Equations 249 (2010)) proved convergence
for a closely related continuous-time system by an argument with monotone moments that carries over
to this chain.

In searches made in December 2026 we found no earlier explicit proof that the exact chain converges
(discrete time, midpoint rule with fair rounding, every `n` and every whole number `ε`): we read the
2008 paper, the relevant parts of the 2007 dissertation, two further papers of Lorenz that describe
the convergence as unproved, the papers named above and several later ones on continuous-opinion
and continuous-time versions, and screened the works citing them in an open citation index, mostly
by title, reading abstracts and full texts where a title suggested relevance. A further search on
11 December 2026 covered Mathlib, several public collections of formal and machine-found proofs and
the issue trackers of some of them, the Palomar registry, Zenodo and DataCite deposits, MathOverflow
and Mathematics Stack Exchange, and arXiv listings from December 2025 to December 2026. We did not
search subscription databases, non-English literature or the printed proceedings version of the
2008 paper, and one closely related article (Bertotti and Delitala, Z. Angew. Math. Phys.) could
not be obtained. So the claim is that this is a machine-checked proof of a stated conjecture, that
its key inequality is close to one Lorenz already proved, and that no earlier explicit proof of the
convergence was located; not that the result is first.

## Theorems and their Lean names

The statements of record are in one file, [Challenge.lean](Challenge.lean): the definitions and
five theorems, with no proofs, importing Mathlib only. [Solution.lean](Solution.lean) proves
exactly those statements from the library in `OpinionGrid/`
([comparator.json](comparator.json)). The explicit movement and distance bounds of item 4 and
the description of the chain as a quadratic stochastic operator are not among those five; their
Lean statements are in the library ([OpinionGrid/Chain.lean](OpinionGrid/Chain.lean)), and the
axiom check below covers them too.

All names are in the namespace `OpinionGrid`. Classes are indexed by `Fin n`, that is
`0, …, n − 1`, where the paper writes `1, …, n`; distances and midpoints do not change under the
shift. The matrix of the paper ([OpinionGrid/Chain.lean](OpinionGrid/Chain.lean)):

```lean
/-- `p_m` for an integer label `m`, zero when `m` is not a class. -/
noncomputable def massAt (p : Fin n → ℝ) (m : ℤ) : ℝ :=
  if h : 0 ≤ m ∧ m < (n : ℤ) then p ⟨m.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0

/-- `π^i_m`: the mass at label `m` if `|i − m| ≤ ε`, and zero otherwise. -/
noncomputable def confident (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) (m : ℤ) : ℝ :=
  if |(i : ℤ) - m| ≤ (ε : ℤ) then massAt p m else 0

noncomputable def offDiag (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  confident ε p i (2 * (j : ℤ) - (i : ℤ) - 1) / 2
    + confident ε p i (2 * (j : ℤ) - (i : ℤ))
    + confident ε p i (2 * (j : ℤ) - (i : ℤ) + 1) / 2

noncomputable def transitionMatrix (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 - ∑ l ∈ Finset.univ.erase i, offDiag ε p i l else offDiag ε p i j

/-- One round: a row vector times the transition matrix. -/
noncomputable def matrixStep (ε : ℕ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, p i * transitionMatrix ε p i k
```

and the conjecture:

```lean
theorem matrix_chain_converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (matrixStep ε)^[t] p) atTop (𝓝 q) ∧ matrixStep ε q = q
```

Convergence is in the product topology of `Fin n → ℝ`, coordinate by coordinate; in finitely many
dimensions that is convergence in every norm. For `n = 0` the simplex is empty and the statement
holds vacuously; for `ε ≤ 1` no pair changes the distribution and the chain is
the identity.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `matrix_chain_converges` | `deffuantWeisbuch_matrix_chain_converges` | Item 1 above: the conjecture, for the chain as the paper defines it. |
| `matrix_step_eq_step` | `matrixStep_eq_step` | Item 2: one round of the matrix chain equals one round of equation (7), on every real vector. |
| `converges` | `deffuantWeisbuch_converges` | The conjecture for the chain of equation (7). |
| `simplex_invariant` | `step_mem_simplex` | One round maps distributions to distributions. |
| `fixed_points` | `step_eq_self_iff` | Item 3: the fixed points among vectors with non-negative entries. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). The toolchain
(Lean 4.36.0) and Mathlib (v4.36.0) are pinned by `lean-toolchain` and `lake-manifest.json`.

```sh
cd opinion-grid
lake exe cache get      # download prebuilt Mathlib (about 5 GB unpacked); avoids compiling it
lake build              # checks every proof in this project
python3 ../check_axioms.py .
```

`lake build` reports five `sorry` warnings, all in `Challenge.lean`, which states the theorems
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

Group the terms of equation (7) by unordered pairs of classes. A pair `i < j` at distance between
`2` and `ε` moves mass `p_i p_j` out of each of `i` and `j` and into the two classes nearest their
midpoint (the same class twice if the midpoint is a class). For the second moment
`E(p) = Σ k² p_k` this lowers `E` by `p_i p_j · d²/2` if the distance `d` is even and by
`p_i p_j · (d² − 1)/2` if it is odd, which is at least `2 p_i p_j` because `d ≥ 2`. The same
meeting changes the distribution by at most `4 p_i p_j` in `ℓ¹`. So each round moves the
distribution by at most twice the energy it loses.

The energy is never negative, so the lengths of all the rounds add up to at most twice the
starting energy. A sequence whose steps have finite total length is a Cauchy sequence, so it
converges; the simplex is closed, so the limit is a distribution; and one round is a continuous
map, so the limit is a fixed point.

A falling energy alone would not be enough. The fixed points form whole line segments (any split
of the population between two neighbouring classes is one), and a sequence could in principle
drift along such a segment for ever. The bound on the total length is what rules that out.

Of the two library files, [OpinionGrid/Operators.lean](OpinionGrid/Operators.lean) holds the general
definitions of a quadratic stochastic operator, of the simplex and of a regular operator, with the
proofs that the simplex is closed and is mapped to itself by such an operator;
[OpinionGrid/Chain.lean](OpinionGrid/Chain.lean) holds the opinion chain and its proofs.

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
