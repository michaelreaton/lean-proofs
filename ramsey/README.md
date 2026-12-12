# A spherical colouring avoiding red triples and blue 21-term progressions

The colouring of ℝⁿ that is red exactly when ⌊14‖x‖²⌋ mod 65 lies in {0, …, 13} contains no red
unit 3-term progression and no blue 21-term progression of spacing √3/2, which settles the case
α² = 3/4 left open in Leung–Yip, arXiv:2611.12360v1; it lies in their family of spherical
colourings, with both of their conditions holding with equality, and is verified in Lean 4.

A two-page paper on this result is in [paper/ramsey.pdf](paper/ramsey.pdf).

## The problem

Let `ℓ_m` be `m` equally spaced collinear points at unit spacing. The notation
`Eⁿ ↛ (ℓ₃, αℓ₂₁)` means that there is a red/blue colouring of Euclidean `n`-space with neither a
red congruent copy of `ℓ₃` nor a blue congruent copy of `αℓ₂₁`. H. C. Leung and C. H. Yip,
*Avoiding short progressions in Euclidean Ramsey theory II* (arXiv:2611.12360v1), Theorem 1.3,
prove this for all positive integers `n` and all `α > 0` except possibly when `α²` is `1/4`,
`1/9`, `2/15` or `3/4`.
[Leung and Yip (arXiv:2611.12360v1)](https://arxiv.org/abs/2611.12360v1)

## What is proved here

**Theorem** (`nonArrow`). For every natural number `n` there is a map `c` from Euclidean `ℝⁿ` to
{red, blue} such that, for all `x` and `v`:

- if `‖v‖ = 1`, then `c(x + kv)` is blue for some integer `0 ≤ k < 3`;
- if `‖v‖ = √(3/4)`, then `c(x + kv)` is red for some integer `0 ≤ k < 21`.

The progressions are parametrised by their first point and step vector, so every translation and
orientation is covered; dimension zero is included and is vacuous. In the notation above this is
`Eⁿ ↛ (ℓ₃, (√3/2)ℓ₂₁)` for every `n`.

The colouring is the one in the first sentence: `colour 65 14 14` is red at `x` exactly when
`⌊14‖x‖²⌋ mod 65 < 14` (its definition); `colour_true_iff` identifies it with the half-open stripe
`Red 65 14 (14‖x‖²)`, and `avoids` proves both properties for that stripe in every real inner
product space. `quadratic_hits` is the general certificate theorem behind the blue half: a cover
of one period by checked rational cells gives a red term in every quadratic sequence
`u k² + β k + γ`, `0 ≤ k < M`, for all real `β` and `γ`.

**What is not proved.** Of the four exceptions left open in arXiv:2611.12360v1, only `α² = 3/4`
is covered here; nothing is proved about `1/4`, `1/9` or `2/15`. The other cases of Leung and
Yip's Theorem 1.3 are not formalised. The equality `G₆₅,₂₁(21/2) = 14` in the notation of their
Lemma 2.2 was found by the independent review's exact rational calculation outside Lean; the Lean
certificate needs only the weak inequality. The statement in the paper's wording of congruent
copies is not one of the statements of this project.

## What is known elsewhere

The colouring belongs to the spherical colourings of G. Currier, K. Moore and C. H. Yip
(*Avoiding short progressions in Euclidean Ramsey theory*, J. Combin. Theory Ser. A 217 (2026),
106080, arXiv:2404.19233), and the proof uses the circular-gap criterion of Leung and Yip
[Lemma 2.2] with a different stripe width: their searches set the stripe width `s` to
`⌊(p − 1)/4⌋`, which is 16 for `p = 65`; here `s = 14`, squared distances are scaled by `R = 14`,
and the blue progression has quadratic coefficient `21/2`. `R = 14 = s` is the left endpoint of
the interval `[s, p/2 − s]` in their condition (7).
[Currier, Moore and Yip (arXiv:2404.19233)](https://arxiv.org/abs/2404.19233)

Searches on 11 December 2026 (arXiv, Semantic Scholar, Zenodo, the authors' code repository and
web searches), partly repeated on 12 December, found no later version of arXiv:2611.12360 and no
other treatment of the four exceptions. OpenAlex, direct Crossref searches, Google Scholar
citation lists, MathOverflow, gist search and the authors' pages were not reached. No priority
claim is made.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[EuclideanRamsey/](EuclideanRamsey/) ([comparator.json](comparator.json)). A reader who wants to
know what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement.nonArrow` | `EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.nonArrow` | The theorem above. |
| `EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.Statement.avoids` | `EuclideanRamsey.ErdosQuadraticCoverThreeQuarters.avoids` | The stripe `Red 65 14 (14‖x‖²)` has both properties in every real inner product space. |
| `EuclideanRamsey.ErdosQuadraticCover.Statement.colour_true_iff` | `EuclideanRamsey.ErdosQuadraticCover.colour_true_iff` | The floor colouring is the stripe colouring. |
| `EuclideanRamsey.ErdosQuadraticCover.Statement.quadratic_hits` | `EuclideanRamsey.ErdosQuadraticCover.quadratic_hits` | The certificate theorem. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd ramsey
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. With cached Mathlib,
`lake build` took about 1 minute on a Linux host with 64 logical CPUs, in a job limited to the time
of 12 of them. The axiom check covers the four statements and their library proofs; they use
`propext`, `Classical.choice` and `Quot.sound` only. The certificate cells are checked by
`decide +kernel`; there is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`; the whole check, from `lake exe cache get` to that verdict, took about 6
minutes on the same host.

## How the proof goes

Set `z_k = 14‖x + kv‖²`; a point is red when `z_k` lies in `[65j, 65j + 14)` for some integer `j`.
For a unit step the second difference `z₀ − 2z₁ + z₂` is 28. If all three points were red, the
second difference of their representatives in `[0, 14)` would lie strictly between −28 and 28
and be congruent to 28 modulo 65, which is impossible.

For a step of squared length 3/4, `z_k = (21/2)k² + βk + γ` with `β = 28⟨x, v⟩` and
`γ = 14‖x‖²`. Reduce `β` and `γ` modulo 65. For each of 190 rational intervals of `β` the file
[EuclideanRamsey/ErdosQuadraticCoverThreeQuartersData.lean](EuclideanRamsey/ErdosQuadraticCoverThreeQuartersData.lean)
gives a path of lifts `−(21/2)k² − βk + 65j` from 0 to 65 whose steps are at most 14; the steps
are affine in `β`, so checking the two endpoints of each interval suffices, and the intervals
cover `[0, 65)`. The kernel checks these conditions, and `quadratic_hits` turns them into a red
term for every real `β` and `γ`.

## How this was made

The parameters 65 and 14 were found, and the proofs written and formalised, by AI systems working
under the author's direction; the proofs are checked by the Lean kernel. The author takes
responsibility for the statements, the proofs and how they are described here. No human
specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
