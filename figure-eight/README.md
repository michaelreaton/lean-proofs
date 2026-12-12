# A Newtonian choreography near the figure eight

A kernel-checked Lean 4.36.0 proof establishes the existence of a collision-free planar Newtonian
choreography of three unit masses with G = 1 and period 2π, whose common curve stays uniformly
within 10⁻⁷ of an explicit Fourier polynomial approximating the classical
Moore–Chenciner–Montgomery figure eight. No new mathematics is claimed. The theorem does not
identify the solution with the classical orbit.

A two-page paper on this proof is in [paper/figure-eight.pdf](paper/figure-eight.pdf).

## The problem

In 1993 C. Moore found numerically a periodic motion of three equal masses under Newton's law of
gravitation in which all three bodies follow one figure-eight-shaped curve, one third of a period
apart: a *choreography*. A. Chenciner and R. Montgomery proved that it exists by a variational
argument, and T. Kapela and P. Zgliczyński gave a computer-assisted proof with local uniqueness
and convexity of each lobe.
[Moore (1993)](https://doi.org/10.1103/PhysRevLett.70.3675)
[Chenciner and Montgomery (2000)](https://arxiv.org/abs/math/0011268)
[Kapela and Zgliczyński (2003)](https://doi.org/10.1088/0951-7715/16/6/302)

## What is proved here

Identify the plane with ℂ. Write `B_k` for entry `k + 40` (counting from zero) of the integer list
`bL` and `S = 4503599627564499`. The polynomial `figureEightApprox` is

    P(t) = 3^(−1/6) Σ_{−40 ≤ k ≤ 40} a_k e^{ikt},   a_0 = 0,   a_k = B_k / (k S) for k ≠ 0.

It has 81 indexed Fourier modes, of which 54 have a nonzero coefficient; the coefficients `a_k`
are rational before the rescaling by `3^(−1/6)`. For a curve `x` write `x_j(t) = x(t + 2πj/3)`
for `j ∈ {0, 1, 2}`, and similarly for `v`.

**Theorem** (`figure_eight_choreography`). There exist `x, v : ℝ → ℂ` such that for every real
`t` the three positions are pairwise distinct and, for each `j`,

    x(t + 2π) = x(t),   |x(t) − P(t)| ≤ 10⁻⁷,
    x_j′ = v_j,   v_j′ = Σ_{ℓ ≠ j} (x_ℓ − x_j) / |x_ℓ − x_j|³.

**What is not proved.** The theorem gives a period `2π`, not the least period. No conclusion is
drawn about exact self-intersections, symmetry, identity with the variational minimiser of
Chenciner and Montgomery, uniqueness or stability. The comparison of `P` with the published
figure eight is numerical and outside Lean: at phase `3π/2` the initial data of Chenciner and
Montgomery (their Figure 1), rescaled to period `2π` and relabelled, agree with `P` to within
`4 × 10⁻⁹` in position and velocity. This is numerical agreement only.

## What is known elsewhere

The existence of the figure eight is due to Chenciner and Montgomery, after Moore's numerical
discovery, and Kapela and Zgliczyński gave a computer-assisted proof; they take priority for the
mathematical result. Qianli Ma earlier formalised in Lean a periodic collision-free solution of
the three-body problem for any three positive masses, Lagrange's equilateral motion (Physlib
pull request #2080, merged 13 November 2026); for equal masses this is a circular choreography.
The enclosure here excludes it: at time zero one side of the triangle for `P` is shorter than 0.69
and another exceeds 1.61, by a computation outside Lean, and the error in each length is at most
`2 × 10⁻⁷`. Earlier releases by Sonny (Zenodo, 27 and 28 November 2026) use validated integration
and a Krawczyk test in Arb for the figure eight and other orbits; Lean checks algebraic and
rational steps there, with the link to the differential equation given in prose. Here the kernel
checks the entire argument from integer data to the equations at every real time. A general Lean
framework for the radii-polynomial method is due to Wang, Mischaikow and Gameiro.
[Physlib #2080](https://github.com/leanprover-community/physlib/pull/2080)
[Sonny, doi:10.5281/zenodo.24593127](https://doi.org/10.5281/zenodo.24593127)
[Sonny, doi:10.5281/zenodo.24634224](https://doi.org/10.5281/zenodo.24634224)
[Wang, Mischaikow and Gameiro, arXiv:2610.02335v3](https://arxiv.org/abs/2610.02335v3)

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statement and imports only
Mathlib. [Solution.lean](Solution.lean) proves it from the library in [FigureEight/](FigureEight/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `FigureEight.Statement.figure_eight_choreography` | `FigureEight.figure_eight_choreography` | The theorem above. |

The definitions it uses: `FS` is a finitely supported integer sequence, stored as a start index
and a list; `bL` is the list of the integers `B_k`; `approxCoeff i` is the coefficient `a_{i−40}`;
`figureEightApprox` is `P`.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

**The build needs a machine with a lot of memory.** Lake builds the certificate files in
parallel. On a Linux host with 64 logical CPUs, in a job limited to the time of 12 of them, a
first run ran out of memory during the build under a 64 GiB limit; the recorded run of the build
and the checks below passed under a 128 GiB limit and peaked at about 102 GiB.

```sh
cd figure-eight
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning, in `Challenge.lean`, which states the theorem without
proving it; `Solution.lean` and the library contain no `sorry`. Lake also notes, for each file, that
Mathlib is designed for use with Lean's module system; the files here are ordinary Lean files, and
this does not affect the build or the checks. The library build also prints a few style-linter
warnings (unused tactics); they do not affect the proofs. With cached Mathlib, `lake build` took
about 9 minutes in the run described above. The axiom check covers the statement and
its library proof; both use `propext`, `Classical.choice` and `Quot.sound` only. The finite
inequalities are decided inside the kernel by `decide +kernel`; there is no `native_decide` and no
added axiom. `lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`; the whole check, from `lake exe cache get` to that verdict, took about 38
minutes on the same host.

## How the proof goes

Work first with an unscaled curve `y`. For `h = π/3` put `σ_k = 2 sin(kh)/√3`, whose six
successive values starting at zero are `0, 1, 1, 0, −1, −1`. Let `Ω` multiply mode `k` by
`σ_k / k`, with multiplier zero at zero, and let `R` reverse indices. For unknown real sequences
`b, ρ ∈ ℓ¹(ℤ)` the equations, with convolution products, are

    b = Ω(E ρ³),   ρ² E (RE) = 1,   where E = Ω b.

With `c_k = b_k / k` as the Fourier coefficients of `y`, the difference of two translates gives
`y(t + h) − y(t − h) = i√3 E(t)`, so `ρ = 1/|E|` is the inverse pair distance, and the first
equation becomes Newton's law with force coefficient `√3`; rescaling positions by `3^(−1/6)`
gives unit coefficients with time unchanged
([FigureEight/FigureEightOrbit.lean](FigureEight/FigureEightOrbit.lean)).

The equations are solved by the Newton–Kantorovich (radii-polynomial) method: a preconditioned
map is shown to contract a ball around an approximate solution
([FigureEight/FigureEightSolve.lean](FigureEight/FigureEightSolve.lean)). The approximate solution
and the preconditioner come from untrusted floating-point computations and enter Lean as integer
literals ([FigureEight/FigureEightData.lean](FigureEight/FigureEightData.lean)); nothing about them
is trusted. The finite checks, split over the `FigureEightCert*` files, are decided by the kernel;
modes beyond the finite window enter through tail estimates proved in Lean. The checks give a contraction
factor below 0.838 on a ball of radius `1.341303 × 10⁻⁸`, and absolute summability turns the
coefficient bound into the uniform `10⁻⁷` estimate on the curve.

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
