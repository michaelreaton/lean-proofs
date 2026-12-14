# A single counterweight tower in Jung's shield architecture

In the scalar model of Jung's shield architecture, no loaded spine attaining the loaded-spine bound
can carry all its counterweights in one tower on a shield for any N ≥ 52. Lean verifies the scalar
exclusion. The derivation of the scalar conditions from the architecture is given separately in
writing. The corresponding thresholds are 36 for the first two shields and 22 for the first
shield.

We found no earlier exclusion for every N above 51 in this architecture in the sources searched.

A four-page paper on this result is in [paper/tower.pdf](paper/tower.pdf). It contains the written
derivation of the scalar conditions.

## The problem

H. C. Jung, *Exact spinal overhangs for 32 through 60 blocks*, v1.0.1 (11 December 2026),
doi:10.5281/zenodo.25078492. At 51 blocks Jung puts all 27 counterweights on the third shield; at
52 he puts six on the first and 22 on the fourth. Both stacks attain the loaded-spine bound, and
Jung leaves the exclusion of all single-tower stacks above 51 as a separate question (§1).

Frictionless blocks of unit length and weight rest on a table ending at zero. The spine
B_1, …, B_k, numbered from the top, carries the rightmost block; t_i is the total weight
transmitted downwards by B_i, with t_0 = 0, t_k = N and increments t_i − t_{i−1} ≥ 1, and
d_i = 1 − (t_{i−1} + ½)/t_i. The loaded-spine bound S*(N) is the maximum of F = Σ d_i over all
heights k ≥ 1 and all such real loads (Jung, doi:10.5281/zenodo.24981304, §2). In the shield
architecture of Jung's §§1–2 a shield sits beside each B_i for 1 ≤ i < k and a bridge bears on B_1
and shield 1; the remaining V = N − 2k blocks are counterweights, here all in one tower at a
common centre on shield j.

## What is proved here

`Admissible`, `score` and `Optimal` are the admissible loads, the objective F and attainment of
the loaded-spine bound. `SingleTowerConditions N k t j y c p u τ` lists the scalar conditions of a
single tower on shield `j`, with shield left ends `y`, bridge centre `c`, tower centre `p` and the
force `u i` and moment `τ i` transmitted to shield `i`: three position bounds, the global moment
inequality, `u i ≥ 0`, `u k = τ k = 0`, the force and moment recursions and two retained contact
inequalities. `NoSingleTower N J` says that for every optimal sequence of height `k` with `2k < N`
these conditions have no solution on any shield `j` with `1 ≤ j < k` and `J j`.

**Theorem** (`mainStatement`). `NoSingleTower N (fun _ => True)` for every N ≥ 52.

**Theorem** (`shieldTwoStatement`). `NoSingleTower N (fun j => j ≤ 2)` for every N ≥ 36.

**Theorem** (`shieldOneStatement`). `NoSingleTower N (fun j => j = 1)` for every N ≥ 22.

`checkN_sound` proves that the finite certificate checker is sound, and `tail_noTower` gives the
analytic argument for N ≥ 256. The controls `control21_shield1`, `control35_shield2` and
`control51_shield3` show that the checker returns false on the supplied inputs just below the
cutoffs (shield 1 at 21, shields 1–2 at 35, all shields at 51), and three further controls show
that corrupted certificates are rejected. `table1_32`, `table1_51`, `table1_52` and `table1_60`
check admissible competitors whose exact scores lie in the intervals of Jung's Table 1.

**What is not proved.** Lean verifies the scalar exclusion only. The derivation of the scalar
conditions from the mechanics of the architecture is written mathematics, in the paper, and is
not formalised; so is the existence of an optimal sequence for each N. The result concerns spines
attaining the loaded-spine bound in this architecture. It gives no conclusion about other
architectures or about stacks below the bound; where physical attainment is unknown, it obstructs
attainment with one tower. It does not prove two towers optimal and does not settle Paterson and
Zwick's Conjecture 3.9. A false result of the checker below a cutoff proves no feasibility claim;
that single towers are feasible at 21, 35 and 51 is an independent numerical check outside Lean.
A tower on the bridge falls outside the placement rule of the architecture.

## What is known elsewhere

Jung's five-block paper (Proposition 3) had already excluded the top shield at the specified
height-seven root for N = 22 and at the highest-scoring tested height for each 23 ≤ N ≤ 130.
Jung's paper on 20 through 31 blocks (§5) asks for an algebraic Farkas proof of infeasibility on
the top shield for all N ≥ 22. Jung's certified stacks have their single tower on shield 2 at 35
blocks and on shield 3 at 51 (Table 1 of the paper on 32 through 60 blocks). The spine and the
equality argument follow Paterson and Zwick and the shield reconstruction of Zha, Zhuang and
Chang.
[Jung, 32 through 60 blocks](https://doi.org/10.5281/zenodo.25078492)
[Jung, five blocks](https://doi.org/10.5281/zenodo.24981304)
[Jung, 20 through 31 blocks](https://doi.org/10.5281/zenodo.24980872)
[Paterson and Zwick (arXiv:0710.2357)](https://arxiv.org/abs/0710.2357v1)
[Zha, Zhuang and Chang (arXiv:2611.37113)](https://arxiv.org/abs/2611.37113v1)

The independent review read all six accessible versions of Jung's three records; the files of a
further record, doi:10.5281/zenodo.24731868, were restricted. DataCite showed the version links,
OpenAlex showed no indexed citations for the three concepts and seven versions, and Semantic
Scholar lacked those DOIs. Searches covered arXiv, Zenodo, GitLab and GitHub issues and
repositories, including public repositories on the overhang problem, and the text, paths, tags and
release pages of 67 public repositories of machine-assisted mathematics. Rate or access limits
affected other calls, including GitHub code search.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [BlockTower/](BlockTower/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `BlockTower.Statement.mainStatement` | `BlockTower.mainStatement` | No scalar single tower on any shield for N ≥ 52. |
| `BlockTower.Statement.shieldTwoStatement` | `BlockTower.shieldTwoStatement` | None on shields 1–2 for N ≥ 36. |
| `BlockTower.Statement.shieldOneStatement` | `BlockTower.shieldOneStatement` | None on shield 1 for N ≥ 22. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd block-stacking
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
three statements, their library proofs, `checkN_sound`, `tail_noTower`, the six controls and the
four Table 1 checks; they use `propext`, `Classical.choice` and `Quot.sound` only. The 234
certificates in the 26 certificate files are checked by kernel evaluation (`decide +kernel`);
there is no `native_decide` and no added axiom. `lake comparator --config comparator.json`
accepted the solution, ending with `Your solution is okay!`. The recorded full check of this
project took about 92 minutes, including the build and the comparator.

## How the proof goes

*Optimal loads.* For N ≥ 3 an optimal spine has height at least two. Deleting an interior load
does not improve the score, which gives (2Δ_i − 1)Δ_{i+1} ≥ t_i; a one-load perturbation rules out
unit increments, so the loads satisfy the stationarity recurrence (t_{i−1} + ½)t_{i+1} = t_i² and
are determined by t_1, with nondecreasing increments. Jung's pair bound gives t_{2m} ≥ m(m + 1)/2,
which bounds the height.

*Placement tests.* Telescoping the force recursion gives u_i = 2i − t_i up to the tower, so
t_i ≤ 2i there, and the position bounds turn the global moment inequality into
2Σx_i + V(x_{j+1} − 1) ≤ 0. A third test bounds the moments transmitted between the shields below
the tower, working upwards from τ_k = 0, and compares the bound with the contact inequality at the
shield just below the tower.

*The finite range 22 ≤ N ≤ 255.* For each N a certificate gives an admissible rational competitor,
whose exact score bounds the optimum from below, and for each height a hint for t_1, bracketed to
within 2 × 10⁻¹². The checker iterates the recurrence with outward rounding on a grid of 10⁻³² and
rejects a height when the terminal load misses N, an increment falls below one, the score falls
short of the competitor or the placement tests exclude every required shield; the pair bound rules
out all larger heights. The 234 certificates contain 7,064 bracket hints and 4,908 competitor
entries.

*The range N ≥ 256.* A fixed competitor scores above 9/2, so k ≥ 5, and the pair bound gives
4k ≤ N. Deletion at index nine forces t_1 > 247/200, hence t_4 > 8, which with nondecreasing
increments excludes every shield j ≥ 4 by the force test. For j ≤ 3 the tower centre lies beyond 1,
so the tower contributes more than V ≥ 2k to the moment while the other centres sum to more than
−2k, contradicting global balance.

## How this was made

The exclusion argument was developed, and the scalar proof formalised, by AI systems working
under the author's direction. An AI system from a different provider reviewed the formalisation
and independently recomputed the optima and the placement tests. The author takes responsibility
for the statements, the proofs and how they are described here. No human specialist has refereed
this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
