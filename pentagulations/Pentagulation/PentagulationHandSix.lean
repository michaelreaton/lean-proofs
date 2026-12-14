import Pentagulation.PentagulationLowerDisk

/-!
# Hand proof of the pentagulation bound: six interior vertices in a chordless leaf

The search-free proof of `Pg(n) ≥ n + 14` for `n ≥ 13` rests on one lemma about
combinatorial disks:

> A chordless disk with interior degrees five, proper bounded faces, a rim of at
> least three vertices, and rim degrees at least four except possibly at the two
> ends of one rim edge, has at least six interior vertices.

This file proves the lemma (`leafSix_of_ear`) from one named topological step,
`EarLemma`. That step says that if every interior vertex has a neighbour on
the rim, two non-adjacent rim vertices have degree at most three. On paper it
is the ear argument: triangulate by fans, so the interior graph is outerplane
and has two ears. Each ear has three consecutive spokes, and the middle one
ends at a rim vertex of degree three whose only interior neighbour is the ear.
`EarLemma` is stated here as a hypothesis, not an axiom. It is proved in
`PentagulationHandGaps` (`earLemma`).

Everything else in the lemma is proved below:

* an interior vertex with no rim neighbour has five interior neighbours, so
  there are six interior vertices (`six_le_of_not_hasRimNeighbour`);
* a chordless disk with no interior vertex has every degree at most two
  (`degree_le_two_of_interior_empty`);
* two non-adjacent low rim vertices cannot both be ends of one rim edge.

Only `PentagulationLowerDisk` is imported, so no search, certificate or
terminal-table module is in the import closure.
-/

namespace Pentagulation.Hand

open LowerBridge
open scoped Classical

section Defs

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

/-- Every edge with both ends on the rim lies on the outer face. -/
def Chordless : Prop := K.TagSafe fun v => decide (K.OnBoundary v)

/-- An outer dart runs from `u` to `w`. -/
def RimAdj (u w : V) : Prop :=
  ∃ d, K.face d = none ∧ K.tail d = u ∧ K.tail (K.reverse d) = w

/-- `u` and `w` are the two ends of a rim edge. -/
def RimEdge (u w : V) : Prop := RimAdj K u w ∨ RimAdj K w u

/-- `v` has a neighbour on the rim. -/
def HasRimNeighbour (v : V) : Prop :=
  ∃ d, K.tail d = v ∧ K.OnBoundary (K.tail (K.reverse d))

/-- A rim vertex of degree at most three. -/
def Low (u : V) : Prop := K.OnBoundary u ∧ K.degree u ≤ 3

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem rimEdge_symm {u w : V} (h : RimEdge K u w) : RimEdge K w u := h.symm

end Defs

/-- **The ear step** (proved as `earLemma` in `PentagulationHandGaps`). In a
chordless disk with interior degrees five,
proper bounded faces and a rim of at least three vertices, if some vertex is
interior and every interior vertex has a rim neighbour, then two rim vertices
of degree at most three are not the ends of one rim edge. -/
def EarLemma : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F),
    K.Regular → K.Proper → Chordless K → 3 ≤ K.boundaryLength →
    K.interiorVertices.Nonempty →
    (∀ v, ¬ K.OnBoundary v → HasRimNeighbour K v) →
    ∃ u w, Low K u ∧ Low K w ∧ u ≠ w ∧ ¬ RimEdge K u w

/-- **The six-vertex lemma.** A chordless disk with interior degrees five,
proper bounded faces, a rim of at least three vertices, and rim degrees at
least four except possibly at the ends `e₁ e₂` of one rim edge, has at least
six interior vertices. -/
def LeafSix : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F),
    K.Regular → K.Proper → Chordless K → 3 ≤ K.boundaryLength →
    ∀ e₁ e₂, RimEdge K e₁ e₂ →
    (∀ u, K.OnBoundary u → u ≠ e₁ → u ≠ e₂ → 4 ≤ K.degree u) →
    6 ≤ K.interiorVertices.card

section Proofs

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

omit [DecidableEq D] in
/-- An interior vertex without a rim neighbour, together with its five
neighbours, gives six interior vertices. -/
theorem six_le_of_not_hasRimNeighbour (hreg : K.Regular) (v : V) (hv : ¬ K.OnBoundary v)
    (hno : ¬ HasRimNeighbour K v) : 6 ≤ K.interiorVertices.card := by
  let S : Finset D := Finset.univ.filter fun d => K.tail d = v
  let N : Finset V := S.image fun d => K.tail (K.reverse d)
  have hS : S.card = 5 := hreg.1 v hv
  have hN : N.card = 5 := by
    rw [Finset.card_image_of_injOn, hS]
    intro d hd e he h
    have hd' : K.tail d = v := (Finset.mem_filter.mp hd).2
    have he' : K.tail e = v := (Finset.mem_filter.mp he).2
    exact K.unique_dart (Prod.ext (hd'.trans he'.symm) h)
  have hvN : v ∉ N := by
    intro h
    obtain ⟨d, hd, hdv⟩ := Finset.mem_image.mp h
    exact K.endpoints_ne d (((Finset.mem_filter.mp hd).2).trans hdv.symm)
  have hsub : insert v N ⊆ K.interiorVertices := by
    intro w hw
    rw [K.mem_interiorVertices]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hv
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
      exact fun hb => hno ⟨d, (Finset.mem_filter.mp hd).2, hb⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hvN, hN] at this
  exact this

/-- With no interior vertex, a chordless disk has every degree at most two:
every dart is outer or reversed outer, and each vertex starts one outer dart and
ends one. -/
theorem degree_le_two_of_interior_empty (hch : Chordless K) (hempty : K.interiorVertices = ∅)
    (u : V) : K.degree u ≤ 2 := by
  have hall (x : V) : K.OnBoundary x := by
    by_contra h
    have hx : x ∈ K.interiorVertices := (K.mem_interiorVertices x).mpr h
    rw [hempty] at hx
    exact absurd hx (Finset.notMem_empty x)
  let A : Finset D := Finset.univ.filter fun d => K.tail d = u ∧ K.face d = none
  let B : Finset D := Finset.univ.filter fun d => K.tail d = u ∧ K.face (K.reverse d) = none
  have hsplit : (Finset.univ.filter fun d => K.tail d = u) ⊆ A ∪ B := by
    intro d hd
    have hdu : K.tail d = u := (Finset.mem_filter.mp hd).2
    rcases hch d (decide_eq_true (hall _)) (decide_eq_true (hall _)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu, h⟩)
  have hA : A.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d hd e he => ?_
    obtain ⟨-, hdu, hdf⟩ := Finset.mem_filter.mp hd
    obtain ⟨-, heu, hef⟩ := Finset.mem_filter.mp he
    exact K.face_simple d e (hdf.trans hef.symm) (hdu.trans heu.symm)
  have hB : B.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d hd e he => ?_
    obtain ⟨-, hdu, hdf⟩ := Finset.mem_filter.mp hd
    obtain ⟨-, heu, hef⟩ := Finset.mem_filter.mp he
    -- the outer darts after `reverse d` and `reverse e` both start at `u`
    have hnd : K.tail (K.next (K.reverse d)) = u := by
      rw [K.facial_step, K.reverse_involutive d, hdu]
    have hne : K.tail (K.next (K.reverse e)) = u := by
      rw [K.facial_step, K.reverse_involutive e, heu]
    have hfd : K.face (K.next (K.reverse d)) = none := (K.face_next _).trans hdf
    have hfe : K.face (K.next (K.reverse e)) = none := (K.face_next _).trans hef
    have h := K.face_simple _ _ (hfd.trans hfe.symm) (hnd.trans hne.symm)
    exact K.reverse.injective (K.next.injective h)
  calc K.degree u = (Finset.univ.filter fun d => K.tail d = u).card := rfl
    _ ≤ (A ∪ B).card := Finset.card_le_card hsplit
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 := by omega

omit [DecidableEq D] in
/-- A rim of at least three vertices has a vertex other than two given ones. -/
theorem exists_boundary_ne (hb : 3 ≤ K.boundaryLength) (e₁ e₂ : V) :
    ∃ u, K.OnBoundary u ∧ u ≠ e₁ ∧ u ≠ e₂ := by
  have hlt : ({e₁, e₂} : Finset V).card < K.boundaryVertices.card := by
    rw [K.card_boundaryVertices]
    exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
  obtain ⟨u, hu, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨u, (K.mem_boundaryVertices u).mp hu, ?_, ?_⟩
  · rintro rfl; simp at hnot
  · rintro rfl; simp at hnot

end Proofs

/-- **The six-vertex lemma from the ear step.** -/
theorem leafSix_of_ear (ear : EarLemma) : LeafSix := by
  intro V D F _ _ _ _ _ _ K hreg hprop hch hb e₁ e₂ he hdeg
  by_contra hlt
  push Not at hlt
  have hnb : ∀ v, ¬ K.OnBoundary v → HasRimNeighbour K v := by
    intro v hv
    by_contra hno
    have := six_le_of_not_hasRimNeighbour K hreg v hv hno
    omega
  have hlow (u : V) (hu : Low K u) : u = e₁ ∨ u = e₂ := by
    by_contra h
    push Not at h
    have := hdeg u hu.1 h.1 h.2
    have := hu.2
    omega
  by_cases hne : K.interiorVertices.Nonempty
  · obtain ⟨u, w, hu, hw, huw, hadj⟩ := ear V D F K hreg hprop hch hb hne hnb
    rcases hlow u hu with rfl | rfl <;> rcases hlow w hw with rfl | rfl
    · exact huw rfl
    · exact hadj he
    · exact hadj (rimEdge_symm K he)
    · exact huw rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨u, hu, h₁, h₂⟩ := exists_boundary_ne K hb e₁ e₂
    have := hdeg u hu h₁ h₂
    have := degree_le_two_of_interior_empty K hch hne u
    omega

end Pentagulation.Hand
