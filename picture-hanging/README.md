# Removing a nail at fixed threshold in the picture-hanging puzzle

For 1 ≤ k ≤ n we turn a k-out-of-(n + 1) picture hanging into a k-out-of-n one. We give a
threshold-preserving puncturing operation that answers Verhoeff's §8 question 6. Below the top
threshold it is a word-independent group substitution. With an input-dependent choice of its
parameters the reduced length increases by at most a factor 1 + (2k + 1)/(n + 1). At the top
threshold a group homomorphism is impossible, and the output is the product of the n nails whatever
the input. The operation can take an optimal word of length 16 to a word of length 36 when the new
optimum is 6. The result is formalised in Lean 4.

We found no earlier answer to question 6 in the public sources searched. One related Zenodo record
has restricted files, and its manuscript could not be read.

A three-page paper on this result is in [paper/nails.pdf](paper/nails.pdf).

## The problem

T. Verhoeff, *The k-out-of-n picture-hanging puzzle: shorter solutions for small k and n − k*,
arXiv:2605.27617v1. A cord is wound around n nails so that the picture falls as soon as any k nails
are removed and stays up if fewer are removed. In the convention of Demaine et al. used in §2 of
the source, a winding is a word in the free group on the nails, removing a set S of nails erases
both signs of each of them, and the picture falls when the result reduces to the identity. The
length of a winding counts the letters of its reduced form. Question 6 of §8 asks for "an
operation that removes a nail while preserving the threshold k, turning a k-out-of-(n+1) solution
into a k-out-of-n one". Pulling out a nail is itself a removal: it lowers the threshold.
[arXiv:2605.27617v1](https://arxiv.org/abs/2605.27617v1)

## What is proved here

`removeNails S` sets the nails of `S` to the identity, `IsSolution k w` is conditions (a)–(c) of
§2 of the source (`w` is not the identity, removing any k nails reduces it to the identity,
removing fewer leaves it nontrivial), and the length is Mathlib's `FreeGroup.norm`. For a
discarded nail `z` and a list `L` of remaining nails, `punctureHom z L` renames the remaining nails
in order and sends `z` to the product of the listed nails, each listed nail to its square and every
other nail to itself.

**Theorem** (`puncture_statement`). Let `L` list k + 1 distinct remaining nails, in any order,
and let `z` be any nail. Then `punctureHom z L` takes every k-out-of-(n + 1) solution to a
k-out-of-n solution.

**Theorem** (`question6`). For k ≤ n every k-out-of-(n + 1) solution `w` yields a k-out-of-n
solution `w'` with (n + 1)|w'| ≤ (n + 2k + 2)|w|. For k < n, `w'` is the image of `w` under some
`punctureHom z L` with `L` listing k + 1 distinct nails, and `z` and `L` are chosen from `w`. For
k = n, the proof chooses the product of the n nails, once each, for every input.

**Theorem** (`top_no_hom`). For k = n no group homomorphism from the free group on n + 1 nails to
the free group on n nails sends an n-out-of-(n + 1) solution to an n-out-of-n solution.

The checks evaluate, in the kernel, Verhoeff's two length-16 solutions of the 2-out-of-4 puzzle
(§6 of the source): the image of the first under the substitution that discards nail 4 and lists
nails 1, 2, 3 is a 2-out-of-3 solution of length 36, attaining equality in the length bound, and
the substitution without the squares fails on a 1-out-of-3 solution on which the squared one
works.

**What is not proved.** The operation neither guarantees shortening nor preserves optimality:
for each of the two length-16 words above, every allowed choice gives a reduced length from 32 to
36 (a computation outside Lean), while the optimum for 2-out-of-3 is 6. It is not claimed to narrow
the gap between constructions and search optima, and Verhoeff's questions 1 and 4 are not
answered. The inequality (n + 1)M(k, n) ≤ (n + 2k + 2)M(k, n + 1) for the least lengths M follows
by applying `question6` to a shortest input; it is not a separate Lean theorem. The length bound
needs the choice of `z` and `L` made from the input: for an arbitrary choice it can fail.

## What is known elsewhere

Wästlund counts the nails needed to keep the picture up, so his threshold is n − k + 1 here. A
preprint of Korea Superintelligence Labs on minimum winding lengths cites Verhoeff and answers the
3-out-of-5 part of his question 2; its deletion operation lowers the threshold. A Zenodo record
of M. Miccinesi (3 November 2026) on minimal picture-hanging words has restricted files, and its
manuscript could not be read.
[Demaine et al. (arXiv:1203.3602)](https://arxiv.org/abs/1203.3602v2)
[Wästlund (arXiv:2102.00984)](https://arxiv.org/abs/2102.00984v1)
[Korea Superintelligence Labs](https://lean.up.railway.app/papers/picture-hanging-v1.pdf)
[Zenodo 23921296](https://doi.org/10.5281/zenodo.23921296)

The December 2026 review searched by title, identifier and terms including puncturing,
shortening and threshold. It found only v1 of the source on arXiv and checked Verhoeff's public
manuscript. OpenAlex reported zero citations and Semantic Scholar an empty citing list, although
the preprint above cites the source; OpenAlex's detailed citing query and Semantic Scholar's
metadata query were rate-limited. Web searches met challenges, rate limits or generic results, and
Zenodo requests returned 403. The review searched GitHub issues and repositories, Verhoeff's
GitLab project, local copies of 67 public repositories of machine-assisted mathematics, the
release lists of 68 such repositories and public listings of recent results. GitHub code search
required sign-in, and deeper release pages, large files and unindexed work may have been missed.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[PictureHanging/](PictureHanging/) ([comparator.json](comparator.json)). A reader who wants to know
what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `PictureHanging.Statement.puncture_statement` | `PictureHanging.puncture_statement` | The substitution preserves the threshold for every permitted choice. |
| `PictureHanging.Statement.question6` | `PictureHanging.question6` | A k-out-of-n solution within the length bound, for every k ≤ n. |
| `PictureHanging.Statement.top_no_hom` | `PictureHanging.top_no_hom` | At k = n no homomorphism works. |

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd picture-hanging
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also notes,
for each file, that Mathlib is designed for use with Lean's module system; the files here are
ordinary Lean files, and this does not affect the build or the checks. The axiom check covers the
three statements and their library proofs; they use `propext`, `Classical.choice` and
`Quot.sound` only. The checks on printed words use kernel evaluation (`decide +kernel`); there is
no `native_decide` and no added axiom. `lake comparator --config comparator.json` accepted the
solution, ending with `Your solution is okay!`.

## How the proof goes

*Removing at least k nails.* If S consists of remaining nails, deleting S after the substitution
equals the substitution applied after deleting S on the original nails, with z kept. So removing
k or more nails still reduces the image to the identity.

*Removing fewer than k nails.* Then at least two listed nails survive; write their surviving
product as aUb. The original word with S deleted is recovered from the image by a decoder read
from right to left: a state among three and an output in the original free group, where the first
listed letter a and the last b swap two states, the interior letters swap another pair, and
unlisted letters pass through. Each letter acts as a permutation of the pairs of state and output,
an inverse letter by the inverse permutation, so free cancellation does not change the result. A
listed square returns to the base state and emits its original letter, and the product aUb emits
z. A trivial image would therefore give a trivial original word, contrary to survival.

*The length bound.* Each occurrence of z costs k extra letters and each occurrence of a listed
nail one. Choosing the k + 2 nails with the least total count A ≤ (k + 2)|w|/(n + 1), discarding
the one of least count and listing the others bounds the extra length by A + (k − 1)m_z ≤
(2k + 1)|w|/(n + 1).

*The top threshold.* At k = n deleting all but one nail removes n nails, so every exponent sum of
the input is zero, and so is every exponent sum of its image under a homomorphism; but an
n-out-of-n solution must survive on each single nail and so has a nonzero exponent sum there. The
product of the n nails is a solution of length n ≤ |w|.

## How this was made

The construction was found, and the proofs developed and formalised, by AI systems working under
the author's direction. An AI system from a different provider reviewed the formalisation and
independently tested the construction. The author takes responsibility for the statements, the
proofs and how they are described here. No human specialist has refereed this work. Corrections
are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
