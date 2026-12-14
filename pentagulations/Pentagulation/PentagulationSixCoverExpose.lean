import Pentagulation.PentagulationSixCoverPath

/-!
# Cutting off an end opposite a chosen outer dart

The shortest arc avoiding the chosen dart gives an exposed end. The
statement keeps both embeddings, so it can be used repeatedly starting
from a fixed port. The interval and chord arguments below adapt the
private proofs in PentagulationHandChorded to the marked version.
-/

namespace Pentagulation.LowerBridge.Disk.ChordArc
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq F] {K : Disk V D F} (A : K.ChordArc)

private def farStart : D := (K.next^[A.span]) A.start

omit [DecidableEq F] in
private theorem farStart_outer : K.face A.farStart = none :=
  (K.face_iterate A.start A.span).trans A.outer

/-- The other arc of the same chord, following the ambient outer face. -/
private def complement : K.ChordArc where
  start := A.farStart
  outer := A.farStart_outer
  chord := K.reverse A.chord
  isChord := (K.isChord_reverse_iff _).mpr A.isChord
  span := K.boundaryLength - A.span
  span_lt := by have := A.span_ge_two; have := A.span_lt; omega
  tail_chord := by
    change K.tail (K.reverse A.chord) =
      K.tail ((K.next^[K.boundaryLength - A.span]) ((K.next^[A.span]) A.start))
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel A.span_lt.le, K.boundary_period _ A.outer]
    exact A.head_chord
  head_chord := by rw [K.reverse_involutive]; exact A.tail_chord

/-- The arc `B` is an oriented subinterval of `A`, including both endpoints. -/
private def Contains (B : K.ChordArc) : Prop :=
  ∃ j : ℕ, B.start = (K.next^[j]) A.start ∧ j + B.span ≤ A.span


private def IsExtreme : Prop := ∀ B : K.ChordArc, A.Contains B → A.span ≤ B.span

private def Avoids (d : D) := ∀ i < A.span, (K.next^[i]) A.start ≠ d

private theorem avoids_or (d : D) : A.Avoids d ∨ A.complement.Avoids d := by
  by_cases h : A.Avoids d
  · exact Or.inl h
  unfold Avoids at h
  push Not at h
  obtain ⟨i, hi, hi'⟩ := h
  right
  intro j hj hj'
  change j < K.boundaryLength - A.span at hj
  change (K.next^[j]) ((K.next^[A.span]) A.start) = d at hj'
  rw [← Function.iterate_add_apply] at hj'
  have h := K.boundary_tail_inj A.start A.outer (a₁ := ⟨i, by omega⟩)
    (a₂ := ⟨j+A.span, by omega⟩) (congrArg K.tail (hi'.trans hj'.symm))
  have : i = j + A.span := congrArg Fin.val h
  omega

private theorem shortest (a : K.ChordArc) (d : D) :
    ∃ B : K.ChordArc, B.Avoids d ∧ B.IsExtreme := by
  have hex : ∃ m, ∃ B : K.ChordArc, B.Avoids d ∧ B.span = m := by
    rcases a.avoids_or d with h | h
    · exact ⟨_,a,h,rfl⟩
    · exact ⟨_,a.complement,h,rfl⟩
  obtain ⟨B,hb,hm⟩ := Nat.find_spec hex
  refine ⟨B,hb,fun C hc => ?_⟩
  rw [hm]
  refine Nat.find_min' hex ⟨C, ?_, rfl⟩
  obtain ⟨j,hj,hl⟩ := hc
  intro i hi
  rw [hj, ← Function.iterate_add_apply]
  exact hb _ (by omega)

private theorem chord_of_extreme (hA : A.IsExtreme) (d : D) (hd : K.IsChord d)
    (i j : Fin (A.span + 1)) (hi : K.tail d = K.tail (A.fence.dart i))
    (hj : K.tail (K.reverse d) = K.tail (A.fence.dart j)) (hij : i.val < j.val) :
    d = K.reverse A.chord := by
  have hw : (K.next^[j.val - i.val]) ((K.next^[i.val]) A.start) = (K.next^[j.val]) A.start := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  let B : K.ChordArc :=
    ⟨(K.next^[i.val]) A.start, (K.face_iterate ..).trans A.outer, K.reverse d,
      (K.isChord_reverse_iff d).mpr hd, j.val - i.val,
      by have := A.span_lt; have := j.isLt; omega,
      hj.trans ((A.tail_arcDart j).trans (congrArg K.tail hw).symm),
      by rw [K.reverse_involutive]; exact hi.trans (A.tail_arcDart i)⟩
  have hmin : A.span ≤ j.val - i.val := hA B ⟨i.val, rfl, by
    change i.val + (j.val - i.val) ≤ A.span
    have := j.isLt
    omega⟩
  have hzero : i.val = 0 := by have := j.isLt; omega
  have hlast : j = Fin.last A.span := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  apply K.unique_dart
  refine Prod.ext ?_ ?_
  · change K.tail d = K.tail (K.reverse A.chord)
    exact hi.trans ((A.tail_arcDart i).trans (by rw [hzero, Function.iterate_zero_apply, A.head_chord]))
  · change K.tail (K.reverse d) = K.tail (K.reverse (K.reverse A.chord))
    rw [K.reverse_involutive, hj, hlast]
    exact congrArg K.tail A.arcDart_last

private theorem piece_tagSafe_of_extreme (S : Fence.Side A.fence) (hA : A.IsExtreme) :
    Hand.Chordless (A.piece S) := by
  intro d hd he
  obtain ⟨i, hi⟩ := (A.boundary_iff S _).mp (of_decide_eq_true hd)
  obtain ⟨j, hj⟩ := (A.boundary_iff S _).mp (of_decide_eq_true he)
  have ht : K.tail d.val = K.tail (A.fence.dart i) := congrArg Subtype.val hi.symm
  have hu : K.tail (K.reverse d.val) = K.tail (A.fence.dart j) := congrArg Subtype.val hj.symm
  have hr : K.tail (K.reverse (K.reverse d.val)) = K.tail (A.fence.dart i) := by rwa [K.reverse_involutive]
  by_cases hdf : K.face d.val = none
  · exact Or.inl ((S.face_none_iff d).mpr (A.outer_dart_in_fence _ hdf i j ht hu))
  by_cases hef : K.face (K.reverse d.val) = none
  · exact Or.inr ((S.face_none_iff (S.reverse d)).mpr (A.outer_dart_in_fence _ hef j i hu hr))
  have hc : K.IsChord d.val :=
    ⟨A.range_tail_fence_subset ⟨i, ht.symm⟩, A.range_tail_fence_subset ⟨j, hu.symm⟩, hdf, hef⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have heq := A.chord_of_extreme hA _ hc _ _ ht hu hij
    exact Or.inr ((S.face_none_iff (S.reverse d)).mpr ⟨Fin.last A.span, by
      change A.arcDart (Fin.last A.span) = K.reverse d.val
      rw [heq, K.reverse_involutive, A.arcDart_last]⟩)
  · have hfin : i = j := Fin.ext hij
    exact (K.endpoints_ne d.val (ht.trans ((congrArg (K.tail ∘ A.fence.dart) hfin).trans hu.symm))).elim
  · have heq := A.chord_of_extreme hA _ ((K.isChord_reverse_iff _).mpr hc) _ _ hu hr hij
    exact Or.inl ((S.face_none_iff d).mpr ⟨Fin.last A.span, by
      have hs := congrArg K.reverse heq
      rw [K.reverse_involutive, K.reverse_involutive] at hs
      exact A.arcDart_last.trans hs.symm⟩)

open Six.Cover
/-- Expose a chordless end away from any chosen rim dart. -/
theorem expose (hch : ¬ Hand.Chordless K) (d : D) (hd : K.face d = none) :
    ∃ (a : K.ChordArc) (c : Cut a), Hand.Chordless c.L ∧ ¬ c.S.keeps d := by
  obtain ⟨a, _⟩ := has_cut hch
  obtain ⟨b, hb, hm⟩ := shortest a d
  obtain ⟨c, hc⟩ := Cut.exists_ordered b
  refine ⟨b,c,?_,?_⟩
  · have h : ∀ (C : K.Fence (b.span+1)), C = b.fence → ∀ S : C.Side,
        Hand.Chordless (S.disk (by have := b.span_ge_two; omega)) := by
      rintro _ rfl S
      exact b.piece_tagSafe_of_extreme S hm
    exact h _ hc c.S
  · intro hk
    have e := hk.resolve_left (fun h => c.outer.1 (hd ▸ h))
    rw [hc] at e
    obtain ⟨i, hi⟩ := e
    change b.arcDart i = d at hi
    by_cases hl : i.val < b.span
    · exact hb i.val hl ((b.arcDart_before i hl).symm.trans hi)
    · rw [arcDart, ite_eq_right hl] at hi
      exact b.isChord.2.2.1 (hi ▸ hd)

end Pentagulation.LowerBridge.Disk.ChordArc
