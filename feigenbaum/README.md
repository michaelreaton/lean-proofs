# A normalised period-doubling fixed point and its spectrum

We formalised in Lean 4 the existence and hyperbolicity of Lanford's Feigenbaum period-doubling
fixed point on the normalised weighted Taylor-coefficient Banach space, with rigorous enclosures
for α and δ and an explicit stable power bound with rate 4/25. On the normalised space the
derivative of period doubling at the certified fixed point has one unstable multiplier δ; on the
full space it has a second one, α². This is a coefficient-space version of Lanford's known result;
no new mathematics is claimed.

A two-page paper on this proof is in [paper/feigenbaum.pdf](paper/feigenbaum.pdf).

## The problem

M. J. Feigenbaum found the universal scaling of period doubling and conjectured that the
period-doubling operator has a fixed point with a single unstable eigenvalue δ ≈ 4.6692. O. E.
Lanford III announced a computer-assisted proof (*A computer-assisted proof of the Feigenbaum
conjectures*, Bull. Amer. Math. Soc. (N.S.) 6 (1982), 427–434) and outlined the ℓ¹
Taylor-coefficient method; Eckmann and Wittwer gave a complete proof.
[Lanford (1982)](https://doi.org/10.1090/S0273-0979-1982-15008-X)
[Feigenbaum (1978)](https://doi.org/10.1007/BF01020332)
[Feigenbaum (1979)](https://doi.org/10.1007/BF01107909)
[Eckmann and Wittwer (1987)](https://doi.org/10.1007/BF01013368)

## What is proved here

Let `X = ℓ¹(ℕ, ℝ)` with its sum norm (`Coeff`). Associate to `a ∈ X` the even function

    G_a(x) = Σ_{j ≥ 0} a_j [(2/5)(x² − 1)]^j   (`fn a x`),   E(a) = G_a(0),

and write `λ(a) = −G_a(1)` (`scale a`). The values of `G_a` on `[−1, 1]` determine `a`.

**Theorem** (`lanford_theorem`). There are a map `T : X → X`, a point `f` with `T f = f`, the
Fréchet derivative `L = DT(f)`, a vector `v`, a continuous linear functional `φ` and numbers `α`,
`δ` with the fields of `IsLanfordFixedPoint`. Near `f` and for `|x| ≤ 1`,
`G_{Ta}(x) = −λ(a)⁻¹ G_a(G_a(λ(a) x))`. The function `g = G_f` is real analytic near `[−1, 1]`,
even, maps the interval into itself, has `g(0) = 1`, decreases strictly on `[0, 1]`, has
`g″(0) < 0` and `g(x) ≤ 1 − (4/5)x²`, and with `α = 1/λ(f)` satisfies `g(x) = −α g(g(x/α))` and
`|α − 2.502907875095892822| ≤ 10⁻¹⁸`. The derivative satisfies `E L = α² E`, so `N = ker E` is
invariant. Inside `N` there is a nonzero `v` with `L v = δ v`, `δ` algebraically simple and
`|δ − 4.669201609103| ≤ 2.5 × 10⁻¹²`; `φ L = δ φ`, `φ(v) = 1`, and on `W = N ∩ ker φ`,
`‖Lⁿ w‖₁ ≤ 3 × 10⁸ (4/25)ⁿ ‖w‖₁` for every `n ≥ 0`.

**Theorem** (`lanford_splitting_theorem`). For any data with these fields there are closed
invariant subspaces `N`, `W` and an eigenvector `u` with `E u = 1`, `φ(u) = 0` and `L u = α² u`,
such that `X = ℝu ⊕ ℝv ⊕ W`, and the spectrum of `L` outside the closed disc of radius `4/25`
consists of exactly `α²` and `δ`, over the reals and for every complexification of `L` on
`ℓ¹(ℕ, ℂ)` (`IsLanfordSplitting`).

**What is not proved.** These statements give neither uniqueness of the fixed point nor
identification with Lanford's particular `g`. They omit analyticity on `|z| < √8` and the
negative Schwarzian of Lanford's Theorem 1. The spectrum is not compared with the one in the
supremum-norm space of Lanford's Theorem 3; compactness is not established; the spectrum inside
the disc of radius `4/25` is not determined, and the estimate makes no assertion of an optimal
stable rate. Lanford's Theorems 4 and 5 are not formalised. Transversality and universal
bifurcation ratios for particular families are outside the result. That only `δ` is unstable on
`N` follows from the splitting and the power bound; the restricted spectrum is not a separate
field.

## What is known elsewhere

The existence and hyperbolicity of the fixed point are due to Lanford, with a complete proof by
Eckmann and Wittwer. The space and operator used here are those of Burbanks, Osbaldestin and
Thurlby (§2), who note that `α²` and `δ` are the only eigenvalues of the derivative outside the
closed unit disc (§3) and enclose `α` and `δ` to over 400 digits (with `α` negative in their
convention). Enclosures to 500 digits are due to Breden, Gonzalez and Mireles James (Theorem 7.2,
where the constants corresponding to `δ` and `−1/α` are denoted `λ₂` and `α₂`). We found no earlier
proof-assistant formalisation of this exact result in the sources checked.
[Burbanks, Osbaldestin and Thurlby, arXiv:2103.05991](https://arxiv.org/abs/2103.05991)
[Breden, Gonzalez and Mireles James, arXiv:2409.20457v2](https://arxiv.org/abs/2409.20457v2)

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [Feigenbaum/](Feigenbaum/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`; the headers of
[Feigenbaum/FeigenbaumLanfordStatement.lean](Feigenbaum/FeigenbaumLanfordStatement.lean) and
[Feigenbaum/FeigenbaumSpectrumStatement.lean](Feigenbaum/FeigenbaumSpectrumStatement.lean) explain
each field.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `Feigenbaum.Statement.lanford_theorem` | `Feigenbaum.lanford_theorem` | The fixed point, its enclosures and the hyperbolicity fields. |
| `Feigenbaum.Statement.lanford_splitting_theorem` | `Feigenbaum.lanford_splitting_theorem` | The invariant splitting and the spectrum outside radius 4/25. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd feigenbaum
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports two `sorry` warnings, in `Challenge.lean`, which states the theorems without
proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes, for each file,
that Mathlib is designed for use with Lean's module system; the files here are ordinary Lean files,
and this does not affect the build or the checks. With cached Mathlib, `lake build` took about 17
minutes on a Linux host with 64 logical CPUs, in a job limited to the time of 12 of them. The axiom
check covers the statements and their library proofs; all use `propext`, `Classical.choice` and
`Quot.sound` only. Finite rational comparisons are decided inside the kernel by `decide +kernel`;
there is no `native_decide` and no added axiom. `lake comparator --config comparator.json` accepted
the solution, ending with `Your solution is okay!`; the whole check, from `lake exe cache get` to
that verdict, took about 33 minutes on the same host.

## How the proof goes

A Newton-type contraction gives `f` in a ball of radius `1.05 × 10⁻¹⁹` about a polynomial of
degree 32 in `x² − 1` with rational coefficients (`cert_fixed`), and a second certificate gives the
eigenpair `(δ, v)` (`cert_eigen_strong`). For the stable bound the certificate removes the
expanding contributions and changes coordinates on the first 33 coefficients; Lean verifies the
finite inverse identities exactly. On each of the first 33 input columns it propagates an
enclosure for the derivative, and for every later input column an analytic estimate bounds the
entire output, including its low coefficients. The finite and tail estimates fit under `0.15984`;
with the perturbation allowance the bound is `0.159840464959008 < 4/25`. Undoing the change of
basis and replacing the approximate deflation by the exact complement `W` give the prefactor,
which is not optimised. The candidate numbers come from untrusted floating-point and exact
rational computations outside Lean, enter as literals, and nothing about them is trusted
([Feigenbaum/FeigenbaumHypCheck.lean](Feigenbaum/FeigenbaumHypCheck.lean),
[Feigenbaum/FeigenbaumHypCert.lean](Feigenbaum/FeigenbaumHypCert.lean)). For `|z| > 4/25` the
inverse series `Σ Lⁿ/zⁿ⁺¹` on the stable space converges in operator norm, which gives the
spectral statement ([Feigenbaum/FeigenbaumSpectrum.lean](Feigenbaum/FeigenbaumSpectrum.lean)).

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
