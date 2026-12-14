# Forty-two points that disjoint unit disks cannot cover

There are 42 rational points that cannot be covered by any family of closed unit disks with
pairwise disjoint interiors, even with tangencies allowed. For the open-disk problem of Bundo and
Nakai, the bounds are 12 ≤ σ ≤ 41, improving their upper bound of 42. The lower bound is theirs.
We give the coordinates and a finite certificate for the upper bound, checked by the Lean 4
kernel.

We found no earlier upper bound of 41 or less in the sources searched. The exact value of σ
remains open.

A three-page paper on this result is in [paper/disks.pdf](paper/disks.pdf).

## The problem

S. Bundo and T. Nakai, *Improved Bounds for Two Unit Disk Covering Problems*, arXiv:2612.13642v1,
§2, call a finite set of the Euclidean plane coverable if it lies in the union of finitely many
pairwise disjoint open disks of radius one, and let σ be the largest n such that every n-point set
is coverable. Their Theorem 1 gives a set of 43 points that is not coverable, so σ ≤ 42, and their
Theorem 3 proves that every 12-point set is coverable, so σ ≥ 12.
[arXiv:2612.13642v1](https://arxiv.org/abs/2612.13642v1)

## What is proved here

`E` is `EuclideanSpace ℝ (Fin 2)`, `P` gives the 42 points `(x, y)/1000` of the integer table
`pts`, and `Coverable` is the definition of Bundo and Nakai, a family of disks being given by its
finite set of centres.

**Theorem** (`noSeparatedAssignment`). Assign each of the 42 points a centre in the plane,
allowing repetitions. If distinct centres are at least two units apart, some point is more than
one unit from its assigned centre.

**Theorem** (`notCoverableClosed`). No family of closed unit disks with pairwise disjoint
interiors, over any index type, covers the 42 points. Tangent disks, and points on the boundary of
two disks, are allowed. `notCoverableOpen` is the same for open disks, and `not_coverable` says
that the 42 points are not coverable in the sense of Bundo and Nakai.

**Theorem** (`sigmaAtMost41`, `sigmaSSupAtMost41`). σ ≤ 41: every n such that all n-point sets of
the plane are coverable is at most 41, and so is the supremum of these n.

**Theorem** (`positiveControl`). The 41 points other than the last one are coverable: three
pairwise disjoint open unit disks cover them. This shows that the definitions are not vacuous for
this configuration; it concerns the deletion of the last point only.

`P_injective` and `card_points` record that the 42 points are distinct. The upper bound needs only
that the table has at most 42 distinct entries, since a set that is not coverable can be enlarged
to any finite size of at least 42.

**What is not proved.** No claim is made that 41 is sharp; the exact value of σ is open. The
separate problem in which disks may overlap but each point must be covered exactly once is not
addressed, and nothing is claimed about its parameter. The positive control says nothing about
the deletion of any other point.

## What is known elsewhere

Inaba proved that every ten points can be covered. The argument of Aloupis, Hearn, Iwasawa and
Uehara gives eleven after correction of a numerical error (Bundo and Nakai, §4.1). For closed
disks with disjoint interiors, Perrault proved the twelve-point guarantee and supplied a Lean
formalisation; for open disks the twelve-point guarantee is Theorem 3 of Bundo and Nakai.
Obstructions of sizes 55 (Elser) and 53 (Okayama, Kiyomi and Uehara) came first. Aloupis et al.
proved a 50-point obstruction and reported a numerical 45-point candidate. Canatan reports a
computer-assisted proof of a 45-point obstruction. Nakai and Bundo gave 44 points before the 43 of
Bundo and Nakai.
[Inaba](http://inabapuzzle.com/hirameki/suuri_4.html)
[Aloupis et al. (CCCG 2012)](https://2012.cccg.ca/papers/paper13.pdf)
[Perrault (arXiv:2612.16399v1)](https://arxiv.org/abs/2612.16399v1)
[Elser (arXiv:1101.3468)](https://arxiv.org/abs/1101.3468)
[Okayama, Kiyomi and Uehara (CCCG 2011)](https://www.cccg.ca/proceedings/2011/papers/paper5.pdf)
[Canatan (doi:10.5281/zenodo.23414161)](https://doi.org/10.5281/zenodo.23414161)

In December 2026 the independent review found no public upper bound of 41 or less. It checked
arXiv, including related lattice problems, and found no second version of Bundo and Nakai or of
Perrault; OpenAlex listed no citations to either. It searched GitHub repositories and issues,
GitLab projects and the file names in 70 public repository trees. GitHub code search required
sign-in, Semantic Scholar was rate-limited, Google required JavaScript and Bing returned
irrelevant results. Direct requests for the Zenodo supplement of Bundo and Nakai and for
Canatan's record failed; the review used their DataCite descriptions.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in [DiskCover/](DiskCover/)
([comparator.json](comparator.json)). A reader who wants to know what is claimed needs to read
only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `DiskCover.Statement.noSeparatedAssignment` | `DiskCover.noSeparatedAssignment` | Every separated assignment of centres leaves a point farther than 1. |
| `DiskCover.Statement.notCoverableClosed` | `DiskCover.notCoverableClosed` | No closed unit disks with disjoint interiors cover the 42 points. |
| `DiskCover.Statement.sigmaAtMost41` | `DiskCover.sigmaAtMost41` | σ ≤ 41. |
| `DiskCover.Statement.sigmaSSupAtMost41` | `DiskCover.sigmaSSupAtMost41` | σ ≤ 41, supremum form. |
| `DiskCover.Statement.positiveControl` | `DiskCover.positiveControl` | Without the last point the set is coverable. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd disk-covering
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
five statements, their library proofs, `notCoverableOpen`, `not_coverable`, the assembled
certificate `certified`, `P_injective` and `card_points`; they use `propext`, `Classical.choice`
and `Quot.sound` only. The finite checks use kernel evaluation (`decide +kernel`); there is no
`native_decide` and no added axiom. `lake comparator --config comparator.json` accepted the
solution, ending with `Your solution is okay!`.

## How the proof goes

*From disks to centres.* A closed cover with disjoint interiors lets us choose one covering centre
per point. Distinct centres are at least two apart, since otherwise their midpoint lies in both
interiors. So the assignment theorem rules out a family of any size, hence also disjoint open
disks, and enlarging the set to any finite size n ≥ 42 keeps the obstruction, so σ ≤ 41.

*From centres to masks.* Suppose an assignment refutes the theorem. The indices assigned to each
used centre form a nonempty class, and these classes partition the indices even if a point
belongs to two tangent disks. Multiplying each coordinate by R = 65,536,000 and adding
134,217,728 makes the points integers; the centres remain real. For a box of possible centre
positions, lower and upper bounds on the squared distance to a point exclude it (lower bound above
R²) or force its membership (upper bound below R², since a second centre covering it would be less
than 2R away); at equality neither test applies. A quadtree of closed boxes, with 20,725 squares
and 15,544 leaves, accounts at each leaf for every subset of undecided points and yields 1,907
conservative candidate masks; extra masks only enlarge the search.

*From masks to a contradiction.* The search picks an uncovered index and branches on every
remaining mask containing it, discarding overlapping masks and those whose centre boxes force a
separation below 2R; the checker verifies that every eligible choice is among the branches. For
some tuples of chosen masks a centre box is split along one coordinate and both children are
checked, each leaf proving that a point is too far from its centre or that two centres are too
close. The certificate uses 2,887 such trees with 97,509 nodes, and all branches close in 19,274
search calls. A numerical search suggested the points; the proof makes no assumption about it.

## How this was made

The points were found, and the proof developed and formalised, by AI systems working under the
author's direction. An AI system from a different provider reviewed the formalisation and
independently checked the obstruction. The author takes responsibility for the statements, the
proofs and how they are described here. No human specialist has refereed this work. Corrections
are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
