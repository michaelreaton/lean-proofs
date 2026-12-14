import Pentagulation.PentagulationLowerCutRegion

/-!
# Rim arcs closed by chords

A chord with a chosen traversal direction determines one rim arc. The arc,
followed by the chord, is an oriented cut fence. Choosing the shortest such
arc is the starting point for extracting a terminal leaf.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F)

def IsChord (d : D) : Prop :=
  K.OnBoundary (K.tail d) ∧ K.OnBoundary (K.tail (K.reverse d)) ∧
    K.face d ≠ none ∧ K.face (K.reverse d) ≠ none

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem isChord_reverse_iff (d : D) : K.IsChord (K.reverse d) ↔ K.IsChord d := by
  unfold IsChord
  rw [K.reverse_involutive d]
  tauto

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem face_iterate (d : D) (j : ℕ) : K.face ((K.next^[j]) d) = K.face d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', K.face_next, ih]

omit [DecidableEq V] [DecidableEq D] in
theorem boundary_period (start : D) (hs : K.face start = none) :
    (K.next^[K.boundaryLength]) start = start := by
  exact (Equiv.Perm.coe_pow K.next _ ▸
    (K.face_isCycleOn none).pow_card_apply ((K.mem_faceDarts start none).mpr hs))

omit [DecidableEq V] [DecidableEq D] in
theorem boundary_tail_inj (start : D) (hs : K.face start = none) :
    Function.Injective (fun i : Fin K.boundaryLength => K.tail ((K.next^[i.val]) start)) := by
  intro i j he
  have hd : ((K.next^[i.val]) start) = ((K.next^[j.val]) start) :=
    K.face_simple _ _ ((K.face_iterate start i.val).trans (K.face_iterate start j.val).symm) he
  apply (K.boundaryDarts start hs).injective
  exact Subtype.ext ((K.boundaryDarts_apply start hs i).trans
    (hd.trans (K.boundaryDarts_apply start hs j).symm))

omit [DecidableEq V] [DecidableEq D] in
theorem exists_boundary_index (d : D) (hd : K.face d = none) {x : V} (hx : K.OnBoundary x) :
    ∃ i : Fin K.boundaryLength, K.tail ((K.next^[i.val]) d) = x := by
  obtain ⟨e, he, hf⟩ := hx
  obtain ⟨i, hi⟩ := (K.boundaryDarts d hd).surjective ⟨e, (K.mem_faceDarts ..).mpr hf⟩
  exact ⟨i, (congrArg K.tail ((K.boundaryDarts_apply d hd i).symm.trans
    (congrArg Subtype.val hi))).trans he⟩

/-- An outer arc followed by a chord directed back to the start. -/
structure ChordArc where
  start : D
  outer : K.face start = none
  chord : D
  isChord : K.IsChord chord
  span : ℕ
  span_lt : span < K.boundaryLength
  tail_chord : K.tail chord = K.tail ((K.next^[span]) start)
  head_chord : K.tail (K.reverse chord) = K.tail start

namespace ChordArc

variable {K} (A : K.ChordArc)

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem span_ge_two : 2 ≤ A.span := by
  by_contra! hn
  interval_cases h : A.span
  · have ht := A.tail_chord
    rw [h, Function.iterate_zero_apply] at ht
    exact K.endpoints_ne A.chord (ht.trans A.head_chord.symm)
  · have he : K.reverse A.chord = A.start := K.unique_dart
      (Prod.ext A.head_chord (by
        change K.tail (K.reverse (K.reverse A.chord)) = K.tail (K.reverse A.start)
        rw [K.reverse_involutive, ← K.facial_step]
        simpa only [h, Function.iterate_one] using A.tail_chord))
    exact A.isChord.2.2.2 (by rw [he]; exact A.outer)

omit [DecidableEq V] [DecidableEq D] in
theorem span_succ_lt : A.span + 1 < K.boundaryLength := by
  by_contra! h
  have he : A.span + 1 = K.boundaryLength := by have := A.span_lt; omega
  have hstep : K.next ((K.next^[A.span]) A.start) = A.start := by
    rw [← Function.iterate_succ_apply' K.next A.span A.start, show A.span.succ = K.boundaryLength from he,
      K.boundary_period A.start A.outer]
  have hd : A.chord = ((K.next^[A.span]) A.start) := K.unique_dart
    (Prod.ext A.tail_chord (by
      change K.tail (K.reverse A.chord) = K.tail (K.reverse ((K.next^[A.span]) A.start))
      rw [← K.facial_step ((K.next^[A.span]) A.start), hstep, A.head_chord]))
  exact A.isChord.2.2.1 (by rw [hd, K.face_iterate]; exact A.outer)

def arcDart (i : Fin (A.span + 1)) : D :=
  if i.val < A.span then (K.next^[i.val]) A.start else A.chord

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem tail_arcDart (i : Fin (A.span + 1)) :
    K.tail (A.arcDart i) = K.tail ((K.next^[i.val]) A.start) := by
  by_cases h : i.val < A.span
  · simp only [arcDart, ite_eq_left h]
  · have he : i.val = A.span := by have := i.isLt; omega
    rw [arcDart, ite_eq_right h, he, A.tail_chord]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem arcDart_before (i : Fin (A.span + 1)) (hi : i.val < A.span) :
    A.arcDart i = (K.next^[i.val]) A.start := by simp only [arcDart, ite_eq_left hi]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem arcDart_last : A.arcDart (Fin.last A.span) = A.chord := by
  simp [arcDart]

omit [DecidableEq V] [DecidableEq D] [DecidableEq F] in
theorem arcDart_face (i : Fin (A.span + 1)) (hi : i.val < A.span) :
    K.face (A.arcDart i) = none :=
  (congrArg K.face (A.arcDart_before i hi)).trans ((K.face_iterate A.start i.val).trans A.outer)

def fence : K.Fence (A.span + 1) where
  dart := A.arcDart
  tail_inj := by
    intro i j h
    have h' : K.tail ((K.next^[i.val]) A.start) = K.tail ((K.next^[j.val]) A.start) := by
      simpa only [Function.comp_apply, A.tail_arcDart] using h
    have hspan := A.span_lt
    have ei : i.val < K.boundaryLength := by have := i.isLt; omega
    have ej : j.val < K.boundaryLength := by have := j.isLt; omega
    exact Fin.ext (congrArg (Fin.val : Fin K.boundaryLength → ℕ) (K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨i.val, ei⟩) (a₂ := ⟨j.val, ej⟩) h'))
  joins i := by
    by_cases hi : i.val < A.span
    · have hr : ((finRotate (A.span + 1)) i).val = i.val + 1 :=
        coe_finRotate_of_ne_last (fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he))
      rw [A.tail_arcDart, hr, A.arcDart_before _ hi,
        ← K.facial_step, Function.iterate_succ_apply']
    · have he : i = Fin.last A.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst i
      rw [finRotate_last, A.arcDart_last, A.tail_arcDart, A.head_chord]
      rfl

omit [DecidableEq V] [DecidableEq D] in
theorem range_tail_fence_subset : Set.range (K.tail ∘ A.fence.dart) ⊆ {x | K.OnBoundary x} := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (A.tail_arcDart i).symm, (K.face_iterate A.start i.val).trans A.outer⟩

omit [DecidableEq V] [DecidableEq D] in
theorem not_takes_outer (S : Fence.Side A.fence) : ¬ S.takes none := by
  let i : Fin (A.span + 1) := ⟨0, Nat.succ_pos _⟩
  have h : K.face (A.fence.dart i) = none := A.arcDart_face _ (by
    have := A.span_ge_two
    change 0 < A.span
    omega)
  exact h ▸ S.not_takes_forward i

end ChordArc

omit [DecidableEq V] [DecidableEq D] in
theorem exists_chordArc (d : D) (h : K.IsChord d) :
    ∃ A : K.ChordArc, A.chord = d := by
  obtain ⟨start, ht, hs⟩ := h.2.1
  obtain ⟨i, hi⟩ := K.exists_boundary_index start hs h.1
  exact ⟨⟨start, hs, d, h, i.val, i.isLt, hi.symm, ht.symm⟩, rfl⟩

omit [DecidableEq V] [DecidableEq D] in
theorem exists_shortest_chordArc (h : ∃ d, K.IsChord d) :
    ∃ A : K.ChordArc, ∀ B : K.ChordArc, A.span ≤ B.span := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨A, _⟩ := K.exists_chordArc d hd
  have he : ∃ m : ℕ, ∃ B : K.ChordArc, B.span = m := ⟨A.span, A, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec he
  exact ⟨B, fun C => by rw [hB]; exact Nat.find_min' he ⟨C, rfl⟩⟩

end Pentagulation.LowerBridge.Disk
