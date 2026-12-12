# Universal optimality of the 600-cell

A Lean 4 proof of the 600-cell case of Cohn and Kumar's universal optimality theorem. Among
120-point subsets of the unit sphere in ℝ⁴, the vertices of the regular 600-cell minimise the
energy of every completely monotonic potential of squared distance, and for strictly completely
monotonic potentials they are the unique minimiser up to orthogonal transformations. This is a
formalisation of known mathematics; no new mathematics is claimed.

A two-page paper on this proof is in [paper/sixcell.pdf](paper/sixcell.pdf).

## The problem

H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
Soc. 20 (2007), 99–148, prove in Theorem 1.2 that sharp configurations and the vertices of the
regular 600-cell minimise `Σ_{x ≠ y} f(|x − y|²)` among configurations on the sphere with the same
number of points, for every completely monotonic `f` on `(0, 4]`, and, for strictly completely
monotonic `f`, only they do, up to orthogonal transformations. The 600-cell is not a sharp
configuration and is treated separately in their §7.
[Cohn and Kumar (2007)](https://doi.org/10.1090/S0894-0347-06-00546-7)

## What is proved here

Put `φ = (1 + √5)/2`. The list `vertices` consists of the eight vectors `±eᵢ`, the sixteen
vectors `(±½, ±½, ±½, ±½)` and the 96 even coordinate permutations of `½(0, ±1, ±φ, ±(φ − 1))`,
with independent signs. For a family `x` of 120 distinct unit vectors in ℝ⁴ put

    E_f(x) = Σ_{i ≠ j} f(‖xᵢ − xⱼ‖²),

so both orders of each pair count. Let `f` be continuous on `(0, 4]`, with every iterated
derivative differentiable on `(0, 4)` and `(−1)ᵏ f⁽ᵏ⁾(r) ≥ 0` for every `k ≥ 0` and `0 < r < 4`; no
value at zero and no derivative at four is needed.

**Theorem** (`cohn_kumar`). The vertices are 120 distinct unit vectors, and for every such `f`
and `x`, `E_f(vertices) ≤ E_f(x)`. If all the interior inequalities are strict, equality holds
exactly when an orthogonal map of ℝ⁴ takes the vertices onto `x` as sets.

**What is not proved.** Lean verifies, for the list above, distinctness, unit norms and the
distribution of inner products; the cells, faces and symmetry group of the 600-cell are outside
the formalisation. The theorem is the 600-cell case only: the general Cohn–Kumar theorem for
sharp configurations is not formalised here. The vanishing of the zonal sums at the vertices is
checked in degrees 1 through 11 and 13 through 18, which is all the proof uses; Cohn and Kumar
state it through degree 19.

## What is known elsewhere

This is a formalisation of known mathematics. Cohn and Kumar [§7] isolate the obstruction at
degree 12 and construct auxiliary polynomials to avoid it, in parallel with the degree-17 code bound
of Andreev and Elkies cited there. The proof here follows the route sketched by Cohn and Woo (*Three-point bounds for
energy minimization*, J. Amer. Math. Soc. 25 (2012), 929–958, Appendix C); the use of degree 18
for the last product follows them. For uniqueness, Cohn and Kumar [§7.3] cite the uniqueness of
the 120-point code due to Böröczky (*Packing of spheres in spaces of constant curvature*, Acta
Math. Acad. Sci. Hungar. 32 (1978), 243–261) and to Boyvalenkov and Danev (*Uniqueness of the
120-point spherical 11-design in four dimensions*, Arch. Math. (Basel) 77 (2001), 360–368); here a
frame count supplies that step. The formal proof also uses binary forms for the positivity of the
zonal sums and a bump perturbation for the equality case. None of these is new mathematics.
[Cohn and Woo (2012)](https://doi.org/10.1090/S0894-0347-2012-00737-1)
[Böröczky (1978)](https://doi.org/10.1007/BF01902361)
[Boyvalenkov and Danev (2001)](https://doi.org/10.1007/PL00000504)

A formal universal-optimality proof is available for at least one other configuration, the
planar triangular lattice (`OAI.AtomicTriangular.universal_energy_minimum` in
`lean/OAI/Analysis/Triangular/Energy/Universal.lean` of the public `openai/math` repository,
accessed 12 December 2026); we have not checked that proof. Prior Lean work on ingredients
includes Delsarte positivity (`daniel-munro/leaps-in-bounds`, pull request #414) and the binary
icosahedral group (Tau Ceti, `TauCeti/RepresentationTheory/SU2/BinaryIcosahedral.lean`).
[openai/math](https://github.com/openai/math)
[leaps-in-bounds](https://github.com/daniel-munro/leaps-in-bounds)

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statement and imports only
Mathlib. [Solution.lean](Solution.lean) proves it from the library in [SixCell/](SixCell/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `SixCell.Statement.cohn_kumar` | `SixCell.cohn_kumar` | The theorem above. |

The definitions it uses: `V` is `EuclideanSpace ℝ (Fin 4)` and `Cloud` is `Fin 120 → V`;
`OnSphere` requires injectivity and unit norms; `energy` sums over ordered pairs of distinct
indices as displayed above; `CompletelyMonotone` and `Strict` are the conditions above, with `≥`
and with `>` respectively, for every order `k ≥ 0`; `vertices` is the list above, stored as
doubled coordinates `a + bφ` with integers `a`, `b`.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd sixcell
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning, in `Challenge.lean`, which states the theorem without
proving it; `Solution.lean` and the library contain no `sorry`. Lake also notes, for each file, that
Mathlib is designed for use with Lean's module system; the files here are ordinary Lean files, and
this does not affect the build or the checks. With cached Mathlib, `lake build` took about 7 minutes
on a Linux host with 64 logical CPUs, in a job limited to the time of 12 of them. The axiom check
covers the statement and its library proof; both use `propext`, `Classical.choice` and `Quot.sound`
only. Five finite facts are decided inside the kernel by `decide +kernel`; there is no
`native_decide` and no added axiom. `lake comparator --config comparator.json` accepted the
solution, ending with `Your solution is okay!`; the whole check, from `lake exe cache get` to that
verdict, took about 18 minutes on the same host.

## How the proof goes

Write `t = 2⟨xᵢ, xⱼ⟩`, so that the potential becomes `f(2 − t)`. A polynomial `p` is admissible
if `Σ_{i ≠ j} p(2⟨xᵢ, xⱼ⟩)` is smallest at the vertices among 120-point sets on the sphere. The
admissible polynomials form a cone that contains the constants, every polynomial nonnegative on
`[−2, 2)` that vanishes at the eight values of `t` taken by the vertices, and the polynomials
`U₀ = 1, U₁ = t, U_{j+2} = t U_{j+1} − U_j` in the degrees where their sum vanishes at
the vertices ([SixCell/SixCellTrace.lean](SixCell/SixCellTrace.lean) proves positivity through
the trace on symmetric powers of SU(2)). A Newton chain of fifteen nodes avoiding degree twelve
then brings every completely monotonic potential into the cone
([SixCell/SixCell.lean](SixCell/SixCell.lean), [SixCell/SixCellBasis.lean](SixCell/SixCellBasis.lean)).
For the equality case a small bump subtracted from a strict potential shows that a minimiser uses
only the eight inner products of the vertices; four vertices with mutual doubled inner product `φ`
then form a frame, and a count of the possible coordinates against that frame, decided in the
kernel, shows that both configurations fill the same list
([SixCell/SixCellRigid.lean](SixCell/SixCellRigid.lean)).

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
