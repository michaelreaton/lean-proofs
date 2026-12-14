import Pentagulation.PentagulationHandGaps
import Pentagulation.PentagulationHandFinal

/-!
# The search-free lower bound

For `n ≥ 13`, every pentagulation of the `n`-gon has at least `n + 14`
pentagons, and `n + 14` is attained. In `Admits n p` the number `p` counts
the pentagonal faces other than the marked `n`-gon; they are the vertices of
the opened dual disk the proof works in.

The lower bound uses no computer search: its dependency cone contains no
search definition and no certificate, and its finite checks concern only the
five positions of a pentagon and `ZMod 2`. The four statements `HandMain`
names as gaps are proved, `ChordedReduction` in `PentagulationHandChorded`
and the other three in `PentagulationHandGaps` from the spoke word of a
chordless disk. Attainment is the strip construction `admits_add_fourteen`,
an explicit family whose three-connectivity is checked by finite computation.

Credit. The dual-disk set-up, the disk identity, the six-vertex lemma for a
triangulated pentagon and the degree arguments at chord ends extend ideas of
Kabenyuk, *Minimal pentagulations of n-gons*, arXiv:2412.09161v1, §3
(Lemmas 3.4, 3.7–3.10, Remark 3.9). That paper states the bound for all
`n ≥ 13` and proves the cases of degree excess two and three by plantri
computation, for `n = 13` only (its Theorems 5.5 and 6.2). The spoke word
with its separation property, the two-mids ear lemma, the leaf and chordless
word bounds and the chorded budget argument for excess at most three are new
here.
-/

namespace Pentagulation.Hand

/-- The three statements of `RemainingGaps` hold. -/
theorem remainingGaps : RemainingGaps := ⟨earLemma, leafRimBound, chordlessRimBound⟩

/-- **Lower bound.** For `n ≥ 13`, a pentagulation of the `n`-gon has at least
`n + 14` pentagons. -/
theorem add_fourteen_le (n p : ℕ) (hn : 13 ≤ n) (h : Admits n p) : n + 14 ≤ p :=
  add_fourteen_le_of_remaining remainingGaps n p hn h

/-- **Exact value.** For `n ≥ 13`, the least number of pentagons in a
pentagulation of the `n`-gon is `n + 14`. -/
theorem isLeast_add_fourteen (n : ℕ) (hn : 13 ≤ n) : IsLeast {p | Admits n p} (n + 14) :=
  isLeast_add_fourteen_of_remaining remainingGaps n hn

end Pentagulation.Hand
