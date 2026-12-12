# The Mertens conjecture is false

We proved in Lean 4, using a kernel-checked numerical certificate, that $M(x)>1.09\sqrt{x}$ and $M(x)<-1.09\sqrt{x}$ each occur for arbitrarily large $x$, formalizing Odlyzko and te Riele’s disproof of the Mertens conjecture.

Lean 4 verifies, on its three standard axioms, that the least positive integer n with M(n)² > n is at most exp(10^238), an explicit upper bound far weaker than the published bound exp(1.96 × 10^19) of Kim and Nguyen, which is stated for the least real x > 1 with |M(x)| ≥ √x. The proof gives existence and an upper bound. The value of that integer, the sign of its Mertens sum, and any narrow window for its location remain undetermined here.

A four-page paper on this formalisation is in
[paper/mertens-lean-paper.pdf](paper/mertens-lean-paper.pdf).

## The problem

The Mertens function `M(x)` is the sum of the Möbius function over the integers from 1 through
the natural floor of `x`. Mertens conjectured that `|M(x)| < √x` for every real `x > 1`.
Odlyzko and te Riele disproved the conjecture in 1985 by showing that `M(x)/√x` exceeds
`1.06` and falls below `−1.009` for arbitrarily large `x`. [Odlyzko and te Riele (1985)](https://doi.org/10.1515/crll.1985.357.138)

## What is proved here

1. **Disproof and signed oscillation.** Each signed inequality holds beyond every real
   threshold, with a separate witness for each sign. This also yields arbitrarily large
   absolute violations and the original 1985 inequalities.
2. **A bounded violation.** With `U = 10^238`, some real `x` in `[1, exp(U)]` satisfies
   `√x < |M(x)|`. Taking its natural floor gives a positive integer `n ≤ exp(U)` with
   `M(n)² > n`. The least such natural number therefore also satisfies the same upper bound.

The signed results bound the limiting extremes of `M(x)/√x` from one side each. The exact
extremes, boundedness of that quotient, and the Riemann hypothesis remain open here.
The phase parameters in the certificate evaluate finite trigonometric sums. They supply
neither a value nor an estimate of the logarithm of a violating integer.

## What is known elsewhere

This is a formalisation of known mathematics. Pintz (1987, Theorem 2, which he credits to
Odlyzko, Pintz and te Riele) gave a strict violation below the explicit bound `exp(3.21 × 10^64)`. Kim and Nguyen give `exp(1.96 × 10^19)` for the least real failure. Hurst obtained stronger
oscillation constants in 2018, with `limsup > 1.826054` and `liminf < −1.837625`. A Zenodo
record by B. Weisz reports still larger constants, verified with external software outside a
proof assistant; we have not examined it.
[Pintz (1987)](https://www.numdam.org/item/AST_1987__147-148__325_0.pdf)
[Kim and Nguyen (arXiv:2502.21021)](https://arxiv.org/abs/2502.21021)
[Hurst (2018)](https://arxiv.org/abs/1610.08551)
[Weisz (Zenodo)](https://doi.org/10.5281/zenodo.23651459)

- The public “Formal Papers” project assumes, through a private axiom, that
  `M(x)/√x ≥ 1.826054` and `M(x)/√x ≤ −1.837625` each occur arbitrarily far out. Its
  disproof follows from that axiom. Its effective criteria also use private axioms.
  [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/ArithmeticFunction/Mertens/EffectiveDisproof.lean)
- Mercuri and Mehta have kernel-checked zeta-zero computations in Lean. The public source
  proves the Riemann hypothesis for `|Im s| < 10011` and the simplicity of the zeros with
  `0 < Im s < 10011`; the authors report much larger heights. Kernel-checked zeta-zero
  computation in Lean therefore precedes the numerical part of this work.
  [Mercuri and Mehta’s zeta project](https://github.com/smmercuri/zeta)
  [Mercuri and Mehta’s report](https://doi.org/10.5281/zenodo.24505502)
- A public conditional Lean bound takes Pintz’s off-line implication, a contour estimate,
  and two numerical bounds attributed to Arb as explicit premises. A related preprint by
  L. H. Gallego claims an unconditional bound near `exp(3.485 × 10^18)` with external Arb
  computations; its narrower positive-window conclusion assumes an additional hypothesis
  (H5 there).
  [Conditional Lean bound](https://github.com/bzyzz/mertens_bound)
  [Preprint](https://doi.org/10.5281/zenodo.23700212)
- Formal Conjectures pull request #9716 (open when inspected in December 2026) states the signed result with `sorry`, and
  its disproof uses that declaration. Pull request #8202 also states integer versions with
  `sorry`. [PR #9716](https://github.com/google-deepmind/formal-conjectures/pull/9716)
  [PR #8202](https://github.com/google-deepmind/formal-conjectures/pull/8202)
- A Rocq development by H. Helfgott reports kernel-checked proofs that `|M(x)| ≤ 0.571 √x` for real
  `33 ≤ x ≤ 10^12`. This is formal work on `M` in another proof assistant and bounds the
  least violation from below; it does not concern the disproof or an upper bound. We have
  read its description and not its sources.
  [Rocq bounds](https://doi.org/10.5281/zenodo.24825652)
- A closed Mathlib pull request contains a Landau theorem for Laplace transforms, and another
  formalises that `M(x) = O(x^(1/2+ε))` for every `ε > 0` implies the Riemann hypothesis.
  [Mathlib #46028](https://github.com/leanprover-community/mathlib4/pull/46028)
  [Mathlib #46101](https://github.com/leanprover-community/mathlib4/pull/46101)

To our knowledge, among the public sources examined in December 2026, no earlier formal proof
without added axioms or unproved premises was found for either the signed disproof or an
explicit upper bound on the least violation. The search covered Lean sources, the libraries or
indexes of several other proof assistants, the Lean Zulip archive, arXiv, Zenodo and Crossref,
and had incomplete coverage of forks, unindexed work, and other proof assistants.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains five definitions and eight statements and imports
only Mathlib. [Solution.lean](Solution.lean) proves those statements from the library in [MertensDisproof/](MertensDisproof/).
The statements are in `MertensDisproof.Statement`. They all refer to the single public
`MertensDisproof.mertens` from the disproof. In `Solution.lean` the located predicates use the
same definition with their original bodies. Lean accepts the original located theorems
directly because their separate library definition of `mertens` has the same body.

| Statement in `Challenge.lean` | Content |
|---|---|
| `mertensConjecture_false` | The conjecture is false. |
| `mertens_large` | The absolute value exceeds `1.09 √x` for arbitrarily large real `x`. |
| `mertens_frequently_gt_109` | The signed positive inequality holds arbitrarily far out. |
| `mertens_frequently_lt_109` | The signed negative inequality holds arbitrarily far out. |
| `odlyzko_te_riele` | The original two signed inequalities in their strict limiting form. |
| `mertens_counterexample_below` | There is a real violation within the stated bound. |
| `mertens_nat_counterexample_below` | There is a positive integer violation within the same bound. |
| `least_mertens_violation_below` | The least integer violation satisfies that bound. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
lake exe cache get
lake build
python3 ../check_axioms.py .
```

From a clean project build directory with cached Mathlib, `lake build` took `43:43.56`
on a Linux host with 64 logical CPUs. GNU time reported a peak RSS of
5,936,296 KiB (5.66 GiB) for the largest process. Concurrent
build jobs can use more memory in total. The build used about 15.5 CPU-hours (38,498 s user
and 17,209 s system time), so it takes correspondingly longer on a machine with fewer cores.

The axiom check covers the eight statements and their eight library proofs. They use
`propext`, `Classical.choice`, and `Quot.sound`. The comparator requires `bwrap` and
checks the statements against `Challenge.lean` and rechecks the proofs in a sandbox.

```sh
lake comparator --config comparator-disproof.json
lake comparator --config comparator-located-bound.json
```

Both comparator configurations accepted the solution on this project, each run ending with
`Your solution is okay!`. The disproof run took 10 h and the located-bound run 6 h 20 min of
wall time; the kernel replay is single-threaded, so allow several hours.

## How the proof works

The signed argument follows the method of A. E. Ingham, “On two conjectures in the theory of
numbers” (1942), which Odlyzko and te Riele used in their disproof. This formalisation uses the
Mellin transform of the summatory Möbius function, Landau’s theorem for nonnegative Laplace
transforms, and a Fejér-weighted sum of residues at critical-line zeros of the zeta function.
An eventual one-sided bound would bound the corresponding signed spectral sum. The two
checked sums contradict those bounds. The located proof stops the transform at `U`,
uses Hadamard’s three-lines theorem from Mathlib and a local contour shift, and compares the stopped mean
with the same checked positive spectral sum.
[Mathlib](https://github.com/leanprover-community/mathlib4)
[Odlyzko and te Riele (1985)](https://doi.org/10.1515/crll.1985.357.138)

The certificate isolates the first 500 positive critical-line zeros and proves simplicity
and completeness on the critical line up to the cutoff. It uses Taylor-model cells with
integer ball arithmetic and an Euler–Maclaurin remainder bound. Fine cells enclose the zeros,
derivatives, and weighted contributions. Coarse cells cover the segment and link every
possible zero to a fine cell. Conjugation supplies the negative ordinates. The located proof
reuses the same data, with additional checks on geometry, the links in shrunk zero
neighbourhoods, and quantitative margins. Lean evaluates the cell and table checks via
`decide +kernel`. The certificate uses no `native_decide` or added axioms.
[Signed certificate](MertensDisproof/MertensCert/FinalSigned.lean)
[Located certificate](MertensDisproof/MertensLocatedBoundCert.lean)

## How this was made

The proofs were found and formalised with AI systems working under the author's direction, and
are checked by the Lean kernel. The author takes responsibility for the statements, the proofs and
how they are described here. No human specialist has refereed this work. Corrections are
welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
