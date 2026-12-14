import Pentagulation.PentagulationHandLeaf
import Pentagulation.PentagulationLowerChordlessOpened
import Pentagulation.PentagulationStrip

/-!
# Hand proof of the pentagulation bound: assembly from the named gaps

This file assembles the search-free lower bound `Pg(n) ≥ n + 14` for `n ≥ 13`
and combines it with the strip construction `admits_add_fourteen` for equality.
The lower bound's dependency cone uses no search definition and no certificate;
the import closure also contains the unused search definitions of
`PentagulationLowerProfiles` and the upper bound's `PentagulationStripCertificate`.

**Proved here and in the imported `PentagulationHand*` files:**

* the reduction of a potential counterexample to its opened dual disk,
  through the existing search-free layers (`openedDisk`, its regularity,
  properness and rim degrees, and the surplus budget `D + s ≤ 3`);
* `j = 6 + 2D + s ≤ 12` interior vertices for that disk;
* the six-vertex lemma `LeafSix` from the ear step (`leafSix_of_ear`);
* the leaf types `(3,3,1)` and `(2,2,2)` (`leaf_types_of_six`);
* the final count, and membership `n + 14` from the existing strip
  construction `admits_add_fourteen`.

**Stated here, proved later.** The four propositions below are passed as
hypotheses in this file, never as axioms. All four are now proved:
`ChordedReduction` in `PentagulationHandChorded` (`chordedReduction`), the
other three in `PentagulationHandGaps` (`earLemma`, `leafRimBound`,
`chordlessRimBound`). The unconditional theorems are in
`PentagulationHandTheorem`.

* `EarLemma`: the topological core of the six-vertex lemma;
* `LeafRimBound`: the equality case, at most seven rim vertices (six
  for ends `(3,3)`);
* `ChordlessRimBound`: a chordless disk with rim degrees at least four
  and at most twelve interior vertices has at most twelve rim vertices;
* `ChordedReduction`: the chorded case from the two leaf lemmas. Its
  geometric frame, two extreme chord arcs with disjoint pieces, the far face
  of a type-`(3,3)` leaf and the opposite quadrilateral, is proved directly
  from plain disk hypotheses in `PentagulationHandChorded`.

So `add_fourteen_le_of` and `isLeast_add_fourteen_of` in this file are
conditional on `Gaps`. The unconditional `Hand.add_fourteen_le` and
`Hand.isLeast_add_fourteen` are in `PentagulationHandTheorem`.
-/

namespace Pentagulation.Hand

open LowerBridge
open scoped Classical

/-- **The chordless whole-disk bound (gap).** -/
def ChordlessRimBound : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F),
    K.Regular → K.Proper → Chordless K →
    (∀ u, K.OnBoundary u → 4 ≤ K.degree u) →
    K.interiorVertices.card ≤ 12 → K.boundaryLength ≤ 12

/-- **The chorded reduction (gap).** Given the two leaf lemmas, a disk with a
chord, interior degrees five, proper faces, rim degrees four or five and
`surplus + #(rim degree five) ≤ 3` has at most twelve rim vertices of
degree four. -/
def ChordedReduction : Prop :=
  LeafSix → LeafRimBound →
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F),
    K.Regular → K.Proper →
    (∀ u, K.OnBoundary u → K.degree u = 4 ∨ K.degree u = 5) →
    K.surplus + (K.boundaryOfDegree 5).card ≤ 3 →
    ¬ Chordless K → (K.boundaryOfDegree 4).card ≤ 12

/-- All stated-but-unproved steps of the hand proof. -/
def Gaps : Prop := EarLemma ∧ LeafRimBound ∧ ChordlessRimBound ∧ ChordedReduction

section Disk

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

omit [DecidableEq D] in
/-- With rim degrees four or five and `D + s ≤ 3`, the disk identity gives
`j = 6 + 2D + s ≤ 12`. -/
theorem card_interior_le_twelve (hreg : K.Regular)
    (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4 ∨ K.degree u = 5)
    (hΔ : K.surplus + (K.boundaryOfDegree 5).card ≤ 3) :
    K.interiorVertices.card ≤ 12 := by
  have he := K.euler_interior_add_four_mul_boundary hreg
  obtain ⟨hb, hs⟩ := K.boundaryLength_eq_four_add_five hdeg
  omega

omit [DecidableEq D] in
/-- The disk-level form of the bound: rim degrees four or five and
`D + s ≤ 3` leave at most twelve rim vertices of degree four. -/
theorem card_boundaryOfDegree_four_le_twelve_of_gaps (gaps : Gaps) (hreg : K.Regular)
    (hprop : K.Proper) (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4 ∨ K.degree u = 5)
    (hΔ : K.surplus + (K.boundaryOfDegree 5).card ≤ 3) :
    (K.boundaryOfDegree 4).card ≤ 12 := by
  obtain ⟨ear, rim, chordless, chorded⟩ := gaps
  by_cases hch : Chordless K
  · have hb := chordless V D F K hreg hprop hch
      (fun u hu => by rcases hdeg u hu with h | h <;> omega)
      (card_interior_le_twelve K hreg hdeg hΔ)
    obtain ⟨hlen, -⟩ := K.boundaryLength_eq_four_add_five hdeg
    omega
  · exact chorded (leafSix_of_ear ear) rim V D F K hreg hprop hdeg hΔ hch

end Disk

/-- **Lower bound, conditional on the named gaps.** -/
theorem add_fourteen_le_of (gaps : Gaps) (n p : ℕ) (hn : 13 ≤ n) (h : Admits n p) :
    n + 14 ≤ p := by
  obtain ⟨hn₃, v, M, hc⟩ := h
  by_contra! hp
  have hdeg : ∀ x, (M.openedDisk hc hn₃).OnBoundary x →
      (M.openedDisk hc hn₃).degree x = 4 ∨ (M.openedDisk hc hn₃).degree x = 5 := by
    intro x _
    obtain ⟨f, hf⟩ := M.openedSide_vert_some hc hn₃ x
    rw [M.openedDisk_degree hc hn₃ x f hf]
    split_ifs <;> simp
  have hfour := M.opened_card_degree_four hc hn₃
  obtain ⟨hm, -⟩ := (M.openedDisk hc hn₃).boundaryLength_eq_four_add_five hdeg
  have hlen := M.opened_boundaryLength hc hn₃
  have hrim := M.card_rimPentagons hc hn₃
  have hsur := M.opened_surplus_add_marked hc hn₃
  have htot := M.sum_dartDegree_sub_three hc
  have hΔ : (M.openedDisk hc hn₃).surplus +
      ((M.openedDisk hc hn₃).boundaryOfDegree 5).card ≤ 3 := by
    omega
  have h := card_boundaryOfDegree_four_le_twelve_of_gaps (M.openedDisk hc hn₃) gaps
    (M.openedDisk_regular hc hn₃) (M.openedDisk_proper hc hn₃) hdeg hΔ
  omega

/-- **Exact value, conditional on the named gaps.** -/
theorem isLeast_add_fourteen_of (gaps : Gaps) (n : ℕ) (hn : 13 ≤ n) :
    IsLeast {p | Admits n p} (n + 14) :=
  ⟨admits_add_fourteen n hn, fun p hp => add_fourteen_le_of gaps n p hn hp⟩

end Pentagulation.Hand
