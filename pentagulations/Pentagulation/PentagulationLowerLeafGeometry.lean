import Pentagulation.PentagulationLowerLeafArc

/-!
# Geometry of the shortest chord arc

All boundary vertices of its side lie on the original rim. Every nonend
retains its degree, and the two ends lose at least one incident edge.
Minimality excludes a second chord within the piece.
-/

namespace Pentagulation.LowerBridge.Disk.ChordArc

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} (A : K.ChordArc)
  (S : Fence.Side A.fence)

noncomputable def piece : Disk S.Verts S.Darts S.Faces :=
  S.disk (by have := A.span_ge_two; omega)

def vertex (i : Fin (A.span + 1)) : S.Verts := S.tail (S.fenceDart i)

omit [DecidableEq V] in
theorem vertex_val (i : Fin (A.span + 1)) :
    (A.vertex S i).val = K.tail ((K.next^[i.val]) A.start) := A.tail_arcDart i

omit [DecidableEq V] in
theorem boundary_iff (x : S.Verts) :
    (A.piece S).OnBoundary x ↔ ∃ i, A.vertex S i = x := by
  constructor
  · rintro ⟨d, ht, hf⟩
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp hf
    exact ⟨i, (congrArg S.tail (Subtype.ext hi)).trans ht⟩
  · rintro ⟨i, rfl⟩
    exact ⟨S.fenceDart i, rfl, (S.face_none_iff _).mpr ⟨i, rfl⟩⟩

theorem degree_filter (x : S.Verts) :
    (A.piece S).degree x = (Finset.univ.filter fun d => K.tail d = x.val ∧ S.keeps d).card := by
  unfold Disk.degree
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hd).2,
      d.property⟩
  · intro d hd
    obtain ⟨ht, hs⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨⟨d, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ht⟩, rfl⟩

theorem degree_eq_of_all_kept (x : S.Verts) (h : ∀ d, K.tail d = x.val → S.keeps d) :
    (A.piece S).degree x = K.degree x.val := by
  rw [A.degree_filter S, Disk.degree]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.left, fun he => ⟨he, h d he⟩⟩

theorem degree_lt_of_missing (x : S.Verts) (d : D) (hd : K.tail d = x.val) (hn : ¬ S.keeps d) :
    (A.piece S).degree x < K.degree x.val := by
  rw [A.degree_filter S, Disk.degree]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩,
    fun he => hn ((Finset.mem_filter.mp (he ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩ :
      d ∈ Finset.univ.filter (fun e => K.tail e = x.val)))).2.2)⟩

theorem piece_regular (h : K.Regular) : (A.piece S).Regular := by
  constructor
  · intro x hx
    have off : x.val ∉ Set.range (K.tail ∘ A.fence.dart) := by
      rintro ⟨i, hi⟩
      exact hx ((A.boundary_iff S x).mpr ⟨i, Subtype.ext hi⟩)
    have all (d : D) (hd : K.tail d = x.val) : S.keeps d :=
      S.keeps_of_off_fence d (hd.symm ▸ x.property) (hd.symm ▸ off)
    rw [A.degree_eq_of_all_kept S x all]
    apply h.1
    rintro ⟨d, hd, hf⟩
    have ha := (all d hd).resolve_left (fun h => A.not_takes_outer S (hf ▸ h))
    obtain ⟨i, hi⟩ := ha
    exact off ⟨i, (congrArg K.tail hi).trans hd⟩
  · intro f
    cases hf : f.val with
    | none => exact (A.not_takes_outer S (hf ▸ f.property)).elim
    | some g =>
      have hsize : (A.piece S).size f = K.size g := by
        unfold Disk.size
        refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro d hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((S.face_some_iff d f).mp (Finset.mem_filter.mp hd).2).trans hf⟩
        · intro d hd
          have he := (Finset.mem_filter.mp hd).2.trans hf.symm
          let d' : S.Darts := ⟨d, Or.inl (he.symm ▸ f.property)⟩
          exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_some_iff d' f).mpr he⟩, rfl⟩
      rw [hsize]
      exact h.2 g

omit [DecidableEq V] in
theorem piece_proper (h : K.Proper) : (A.piece S).Proper :=
  S.disk_proper _ h (A.not_takes_outer S)

theorem boundary_degree_ge_two (i : Fin (A.span + 1)) :
    2 ≤ (A.piece S).degree (A.vertex S i) := by
  let j := (finRotate (A.span + 1)).symm i
  let d := S.fenceDart i
  let e := S.reverse (S.fenceDart j)
  have htail : S.tail e = A.vertex S i := by
    apply Subtype.ext
    change K.tail (K.reverse (A.fence.dart j)) = K.tail (A.fence.dart i)
    rw [A.fence.joins, show finRotate (A.span + 1) j = i from Equiv.apply_symm_apply _ _]
  have hne : d ≠ e := fun he => A.fence.dart_ne_reverse (by have := A.span_ge_two; omega)
    i j (congrArg Subtype.val he)
  exact Finset.one_lt_card.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
    e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩, hne⟩

theorem degree_nonend (i : Fin (A.span + 1)) (hi : 0 < i.val) (hi' : i.val < A.span) :
    (A.piece S).degree (A.vertex S i) = K.degree (A.vertex S i).val := by
  apply A.degree_eq_of_all_kept S
  intro d hd
  let base := S.fenceDart i
  obtain ⟨m, hm⟩ := K.vertex_orbit base.val d hd.symm
  have step (d' : S.Darts) (ht : K.tail d'.val = (A.vertex S i).val) :
      (S.next (S.reverse d')).val = K.next (K.reverse d'.val) := by
    by_cases h : S.takes (K.face (K.reverse d'.val))
    · exact S.next_bounded (S.reverse d') h
    · obtain ⟨j, hj⟩ := (S.reverse d').property.resolve_left h
      have he : S.reverse d' = S.fenceDart j := Subtype.ext hj.symm
      have hr : K.reverse (A.fence.dart j) = d'.val := by
        change A.fence.dart j = K.reverse d'.val at hj
        rw [hj, K.reverse_involutive]
      have hji : finRotate (A.span + 1) j = i := A.fence.tail_inj
        ((A.fence.joins j).symm.trans ((congrArg K.tail hr).trans ht))
      have hj' : j.val < A.span := by
        by_contra! hn
        have hlast : j = Fin.last A.span := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        have hiz : (0 : Fin (A.span + 1)) = i := by rwa [hlast, finRotate_last] at hji
        exact (Nat.ne_of_gt hi) ((congrArg Fin.val hiz).symm)
      have hjval : j.val + 1 = i.val := by
        rw [← hji, coe_finRotate_of_ne_last (fun he => (Nat.ne_of_lt hj') (congrArg Fin.val he))]
      rw [he, S.next_fence, hji]
      change A.arcDart i = K.next (K.reverse d'.val)
      change A.arcDart j = K.reverse d'.val at hj
      rw [← hj, A.arcDart_before i hi', A.arcDart_before j hj', ← hjval,
        Function.iterate_succ_apply']
  have hmatch (j : ℕ) : (((S.next ∘ S.reverse)^[j]) base).val = ((K.next ∘ K.reverse)^[j]) base.val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', Function.comp_apply]
      rw [step, ih]
      rw [ih]
      exact Fence.Side.iterate_rot_tail (K := K) _ _
  exact (hm ▸ (hmatch m ▸ (((S.next ∘ S.reverse)^[m]) base).property))

theorem degree_right_lt :
    (A.piece S).degree (A.vertex S (Fin.last A.span)) <
      K.degree (A.vertex S (Fin.last A.span)).val := by
  let d := (K.next^[A.span]) A.start
  apply A.degree_lt_of_missing S _ d (by simpa only [Fin.val_last] using (A.vertex_val S (Fin.last A.span)).symm)
  intro h
  have hf : K.face d = none := (K.face_iterate A.start A.span).trans A.outer
  obtain ⟨j, hj⟩ := h.resolve_left (fun h => A.not_takes_outer S (hf ▸ h))
  by_cases hj' : j.val < A.span
  · change A.arcDart j = d at hj
    rw [A.arcDart_before j hj'] at hj
    have ht := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨j.val, by have := A.span_lt; omega⟩) (a₂ := ⟨A.span, A.span_lt⟩) (congrArg K.tail hj)
    exact (Nat.ne_of_lt hj') (congrArg Fin.val ht)
  · have he : j = Fin.last A.span := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    change A.arcDart j = d at hj
    rw [he, A.arcDart_last] at hj
    exact A.isChord.2.2.1 (hj.symm ▸ hf)

theorem degree_left_lt :
    (A.piece S).degree (A.vertex S 0) < K.degree (A.vertex S 0).val := by
  let d := K.next.symm A.start
  have hstep : K.next d = A.start := K.next.apply_symm_apply _
  have hf : K.face d = none := by rw [← K.face_next d, hstep]; exact A.outer
  apply A.degree_lt_of_missing S _ (K.reverse d) ((K.facial_step d).symm.trans
    ((congrArg K.tail hstep).trans (A.vertex_val S 0).symm))
  intro h
  have hd := S.keeps_reverse _ h
  rw [K.reverse_involutive] at hd
  obtain ⟨j, hj⟩ := hd.resolve_left (fun h => A.not_takes_outer S (hf ▸ h))
  by_cases hj' : j.val < A.span
  · change A.arcDart j = d at hj
    rw [A.arcDart_before j hj'] at hj
    have ht : (K.next^[j.val + 1]) A.start = A.start := by
      rw [Function.iterate_succ_apply', hj, hstep]
    have he := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨j.val + 1, by have := A.span_lt; omega⟩)
      (a₂ := ⟨0, by have := A.span_lt; omega⟩) (congrArg K.tail ht)
    have hv := congrArg Fin.val he
    change j.val + 1 = 0 at hv
    omega
  · have he : j = Fin.last A.span := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    change A.arcDart j = d at hj
    rw [he, A.arcDart_last] at hj
    exact A.isChord.2.2.1 (hj.symm ▸ hf)

omit [DecidableEq V] in
theorem outer_dart_in_fence (d : D) (hd : K.face d = none)
    (i j : Fin (A.span + 1)) (hi : K.tail d = K.tail (A.fence.dart i))
    (hj : K.tail (K.reverse d) = K.tail (A.fence.dart j)) : d ∈ Set.range A.fence.dart := by
  rw [show K.tail (A.fence.dart i) = _ from A.tail_arcDart i] at hi
  rw [show K.tail (A.fence.dart j) = _ from A.tail_arcDart j] at hj
  have he : d = (K.next^[i.val]) A.start :=
    K.face_simple _ _ (hd.trans ((K.face_iterate A.start i.val).trans A.outer).symm) hi
  have he' : K.tail ((K.next^[i.val + 1]) A.start) = K.tail ((K.next^[j.val]) A.start) := by
    rw [Function.iterate_succ_apply', ← he, K.facial_step]
    exact hj
  have hspan := A.span_succ_lt
  have heq := K.boundary_tail_inj A.start A.outer
    (a₁ := ⟨i.val + 1, by have := i.isLt; omega⟩) (a₂ := ⟨j.val, by have := j.isLt; omega⟩) he'
  have hval : i.val + 1 = j.val := congrArg Fin.val heq
  exact ⟨i, (A.arcDart_before i (by have := j.isLt; omega)).trans he.symm⟩

omit [DecidableEq V] in
private theorem shorter_or_chord (hshort : ∀ B : K.ChordArc, A.span ≤ B.span)
    (d : D) (hd : K.IsChord d) (i j : Fin (A.span + 1))
    (hi : K.tail d = K.tail (A.fence.dart i))
    (hj : K.tail (K.reverse d) = K.tail (A.fence.dart j)) (hij : i.val < j.val) :
    d = K.reverse A.chord := by
  have hstep : (K.next^[j.val - i.val]) ((K.next^[i.val]) A.start) = (K.next^[j.val]) A.start := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  let B : K.ChordArc :=
    ⟨(K.next^[i.val]) A.start, (K.face_iterate ..).trans A.outer, K.reverse d,
      (K.isChord_reverse_iff d).mpr hd, j.val - i.val,
      by have := A.span_lt; have := j.isLt; omega,
      hj.trans ((A.tail_arcDart j).trans (congrArg K.tail hstep).symm),
      by rw [K.reverse_involutive]; exact hi.trans (A.tail_arcDart i)⟩
  have hmin : A.span ≤ j.val - i.val := hshort B
  have hzero : i.val = 0 := by have := j.isLt; omega
  have hlast : j = Fin.last A.span := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  apply K.unique_dart
  refine Prod.ext ?_ ?_
  · change K.tail d = K.tail (K.reverse A.chord)
    exact hi.trans ((A.tail_arcDart i).trans (by rw [hzero, Function.iterate_zero_apply, A.head_chord]))
  · change K.tail (K.reverse d) = K.tail (K.reverse (K.reverse A.chord))
    rw [K.reverse_involutive, hj, hlast]
    exact congrArg K.tail A.arcDart_last

omit [DecidableEq V] in
theorem piece_tagSafe (hshort : ∀ B : K.ChordArc, A.span ≤ B.span) :
    (A.piece S).TagSafe (fun x => decide ((A.piece S).OnBoundary x)) := by
  intro d hd he
  obtain ⟨i, hi⟩ := (A.boundary_iff S _).mp (of_decide_eq_true hd)
  obtain ⟨j, hj⟩ := (A.boundary_iff S _).mp (of_decide_eq_true he)
  have ht : K.tail d.val = K.tail (A.fence.dart i) := congrArg Subtype.val hi.symm
  have ht' : K.tail (K.reverse d.val) = K.tail (A.fence.dart j) := congrArg Subtype.val hj.symm
  by_cases hdf : K.face d.val = none
  · exact Or.inl ((S.face_none_iff d).mpr (A.outer_dart_in_fence _ hdf _ _ ht ht'))
  by_cases hef : K.face (K.reverse d.val) = none
  · refine Or.inr ((S.face_none_iff (S.reverse d)).mpr (A.outer_dart_in_fence _ hef j i ht' ?_))
    change K.tail (K.reverse (K.reverse d.val)) = K.tail (A.fence.dart i)
    rwa [K.reverse_involutive]
  have hchord : K.IsChord d.val :=
    ⟨A.range_tail_fence_subset ⟨i, ht.symm⟩, A.range_tail_fence_subset ⟨j, ht'.symm⟩, hdf, hef⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have heq := A.shorter_or_chord hshort _ hchord _ _ ht ht' hij
    exact Or.inr ((S.face_none_iff (S.reverse d)).mpr ⟨Fin.last A.span, by
      change A.arcDart (Fin.last A.span) = K.reverse d.val
      rw [heq, K.reverse_involutive, A.arcDart_last]⟩)
  · have hfin : i = j := Fin.ext hij
    exact (K.endpoints_ne d.val (ht.trans ((congrArg (K.tail ∘ A.fence.dart) hfin).trans ht'.symm))).elim
  · have hr : K.tail (K.reverse (K.reverse d.val)) = K.tail (A.fence.dart i) := by
      rwa [K.reverse_involutive]
    have heq := A.shorter_or_chord hshort _ ((K.isChord_reverse_iff _).mpr hchord) _ _ ht' hr hij
    exact Or.inl ((S.face_none_iff d).mpr ⟨Fin.last A.span, by
      have hs := congrArg K.reverse heq
      rw [K.reverse_involutive, K.reverse_involutive] at hs
      exact A.arcDart_last.trans hs.symm⟩)

end Pentagulation.LowerBridge.Disk.ChordArc
