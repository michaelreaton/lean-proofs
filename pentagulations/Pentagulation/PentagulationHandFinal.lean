import Pentagulation.PentagulationHandChorded

/-!
# Remaining hypotheses for the search-free pentagulation bound

The chorded reduction follows from the local leaf bounds. The named
hypotheses below isolate the three interior graph arguments that this file
still assumes; `PentagulationHandGaps` proves them and
`PentagulationHandTheorem` states the unconditional theorems.
The disk approach builds on Kabenyuk, *Minimal pentagulations of n-gons*,
arXiv:2412.09161v1, §3, Lemmas 3.4–3.10 and Remark 3.9.
-/

namespace Pentagulation.Hand

/-- The interior graph statements needed for the search-free bound. -/
def RemainingGaps : Prop := EarLemma ∧ LeafRimBound ∧ ChordlessRimBound

/-- The lower bound from the remaining interior graph statements. -/
theorem add_fourteen_le_of_remaining (gaps : RemainingGaps) (n p : ℕ) (hn : 13 ≤ n)
    (h : Admits n p) : n + 14 ≤ p :=
  add_fourteen_le_of ⟨gaps.1, gaps.2.1, gaps.2.2, chordedReduction⟩ n p hn h

/-- The exact value from the remaining interior graph statements. -/
theorem isLeast_add_fourteen_of_remaining (gaps : RemainingGaps) (n : ℕ) (hn : 13 ≤ n) :
    IsLeast {p | Admits n p} (n + 14) :=
  isLeast_add_fourteen_of ⟨gaps.1, gaps.2.1, gaps.2.2, chordedReduction⟩ n hn

end Pentagulation.Hand
