import Pentagulation.PentagulationHandMain
import Pentagulation.PentagulationLowerLeafGeometry
import Pentagulation.PentagulationLowerCutPath

/-!
# The chorded branch of the search-free pentagulation bound

The chord-arc and far-face geometry here works directly from plain disk
hypotheses. The surplus budget is charged to two leaves after
counting their disjoint interiors. For the disk argument underlying
this branch, see Kabenyuk, *Minimal pentagulations of n-gons*,
arXiv:2412.09161v1, §3, Lemmas 3.4–3.10 and Remark 3.9.
-/

namespace Pentagulation.LowerBridge.Disk.ChordArc

open scoped Classical

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} (A : K.ChordArc)

/-- The initial rim dart on the complementary side of the chord. -/
private def farStart : D := (K.next^[A.span]) A.start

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

private theorem contains_self : A.Contains A := ⟨0, rfl, by omega⟩

private theorem contains_trans {B C : K.ChordArc} (hB : A.Contains B) (hC : B.Contains C) :
    A.Contains C := by
  obtain ⟨i, hi, hB⟩ := hB
  obtain ⟨j, hj, hC⟩ := hC
  refine ⟨j + i, ?_, by omega⟩
  rw [hj, hi, Function.iterate_add_apply]

/-- A terminal arc minimizes span against its own oriented subintervals. -/
private def IsExtreme : Prop := ∀ B : K.ChordArc, A.Contains B → A.span ≤ B.span

private theorem exists_extreme_in : ∃ B : K.ChordArc, A.Contains B ∧ B.IsExtreme := by
  have he : ∃ m, ∃ B : K.ChordArc, A.Contains B ∧ B.span = m :=
    ⟨A.span, A, A.contains_self, rfl⟩
  obtain ⟨B, hB, heq⟩ := Nat.find_spec he
  refine ⟨B, hB, fun C hC => ?_⟩
  rw [heq]
  exact Nat.find_min' he ⟨C, A.contains_trans hB hC, rfl⟩

private theorem exists_extreme_pair (h : ∃ d, K.IsChord d) :
    ∃ A B : K.ChordArc, A.IsExtreme ∧ B.IsExtreme ∧ A.complement.Contains B := by
  obtain ⟨A, hA⟩ := K.exists_shortest_chordArc h
  obtain ⟨B, hB, hB'⟩ := A.complement.exists_extreme_in
  exact ⟨A, B, fun C _ => hA C, hB', hB⟩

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

private theorem piece_boundaryLength (S : Fence.Side A.fence) : (A.piece S).boundaryLength = A.span + 1 := by
  unfold Disk.boundaryLength
  conv_rhs => rw [← Fintype.card_fin (A.span + 1), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun i _ => S.fenceDart i) ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_none_iff _).mpr ⟨i, rfl⟩⟩
  · intro i _ j _ h
    exact A.fence.dart_injective (congrArg Subtype.val h)
  · intro d hd
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp (Finset.mem_filter.mp hd).2
    exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩

private theorem left_vertex (S : Fence.Side A.fence) : (A.vertex S 0).val = K.tail (K.reverse A.chord) :=
  (A.vertex_val S 0).trans A.head_chord.symm

private theorem right_vertex (S : Fence.Side A.fence) : (A.vertex S (Fin.last A.span)).val = K.tail A.chord :=
  congrArg K.tail A.arcDart_last

private theorem kept_boundary_iff (S : Fence.Side A.fence) {x : V} (hx : K.OnBoundary x) :
    S.keepsVertex x ↔ x ∈ Set.range (K.tail ∘ A.fence.dart) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    obtain ⟨d, hd, hf⟩ := hx
    have he := S.keeps_of_off_fence d (hd.symm ▸ h) (hd.symm ▸ hn)
    obtain ⟨i, hi⟩ := he.resolve_left (fun h => A.not_takes_outer S (hf ▸ h))
    exact hn ⟨i, (congrArg K.tail hi).trans hd⟩
  · rintro ⟨i, rfl⟩
    exact ⟨A.fence.dart i, Or.inr ⟨i, rfl⟩, rfl⟩

variable {A} {B : K.ChordArc}

private theorem Contains.walk (h : A.Contains B) :
    ∃ j : ℕ, j + B.span ≤ A.span ∧
      ∀ i : ℕ, (K.next^[i]) B.start = (K.next^[j + i]) A.start := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, h, fun i => ?_⟩
  rw [hj, add_comm j i, Function.iterate_add_apply]

private theorem complement_walk (h : A.complement.Contains B) :
    ∃ j : ℕ, j + B.span + A.span ≤ K.boundaryLength ∧
      ∀ i : ℕ, (K.next^[i]) B.start = (K.next^[A.span + j + i]) A.start := by
  obtain ⟨j, hj, hw⟩ := h.walk
  have ha := A.span_lt
  change j + B.span ≤ K.boundaryLength - A.span at hj
  refine ⟨j, by omega, fun i => ?_⟩
  rw [hw]
  change (K.next^[j + i]) ((K.next^[A.span]) A.start) = _
  rw [← Function.iterate_add_apply, show j + i + A.span = A.span + j + i by omega]

private theorem complement_tail_indices (h : A.complement.Contains B)
    (i : Fin (A.span + 1)) (j : Fin (B.span + 1))
    (he : K.tail (A.fence.dart i) = K.tail (B.fence.dart j)) :
    (i.val = A.span ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = B.span) := by
  obtain ⟨k, hk, hw⟩ := complement_walk h
  have hi := i.isLt
  have hj := j.isLt
  have ha := A.span_lt
  change K.tail (A.arcDart i) = K.tail (B.arcDart j) at he
  rw [A.tail_arcDart, B.tail_arcDart, hw] at he
  by_cases hn : A.span + k + j.val < K.boundaryLength
  · have heq := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨A.span + k + j.val, hn⟩) he
    have heq' := congrArg Fin.val heq
    change i.val = A.span + k + j.val at heq'
    omega
  · rw [show A.span + k + j.val = K.boundaryLength by omega, K.boundary_period _ A.outer] at he
    have heq := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨0, by omega⟩) he
    have heq' := congrArg Fin.val heq
    change i.val = 0 at heq'
    omega

private theorem complement_no_common_outer (h : A.complement.Contains B)
    {d : D} (hd : K.face d = none) :
    ¬ (d ∈ Set.range A.fence.dart ∧ d ∈ Set.range B.fence.dart) := by
  rintro ⟨⟨i, rfl⟩, j, hj⟩
  have hni : i.val ≠ A.span := by
    intro hh
    have he : i = Fin.last A.span := Fin.ext hh
    subst i
    exact A.isChord.2.2.1 (A.arcDart_last ▸ hd)
  have hnj : j.val ≠ B.span := by
    intro hh
    have he : j = Fin.last B.span := Fin.ext hh
    subst j
    change K.face (A.fence.dart i) = none at hd
    rw [← hj] at hd
    change K.face (B.arcDart (Fin.last B.span)) = none at hd
    rw [B.arcDart_last] at hd
    exact B.isChord.2.2.1 hd
  exact (complement_tail_indices h i j (congrArg K.tail hj.symm)).elim
    (fun hi => hni hi.1) (fun hi => hnj hi.2)

private theorem span_eq_of_shared (h : A.complement.Contains B) (hc : B.chord = K.reverse A.chord) :
    A.span + B.span = K.boundaryLength := by
  obtain ⟨k, hk, hw⟩ := complement_walk h
  have hb := B.span_ge_two
  have ha := A.span_ge_two
  by_contra hn
  have hlast : K.tail ((K.next^[B.span]) B.start) = K.tail A.start := by
    rw [← B.tail_chord, hc, A.head_chord]
  have hstart : K.tail B.start = K.tail ((K.next^[A.span]) A.start) := by
    rw [← B.head_chord, hc, K.reverse_involutive, A.tail_chord]
  rw [show B.start = _ from hw 0, add_zero] at hstart
  have heq := K.boundary_tail_inj A.start A.outer
    (a₁ := ⟨A.span + k, by omega⟩) (a₂ := ⟨A.span, A.span_lt⟩) hstart
  have hv : A.span + k = A.span := congrArg Fin.val heq
  rw [hw] at hlast
  have heq' := K.boundary_tail_inj A.start A.outer
    (a₁ := ⟨A.span + k + B.span, by omega⟩) (a₂ := ⟨0, by omega⟩) hlast
  have hv' : A.span + k + B.span = 0 := congrArg Fin.val heq'
  omega

private theorem shared_start (h : A.complement.Contains B) (hc : B.chord = K.reverse A.chord) :
    B.start = A.farStart := by
  obtain ⟨k, hk, hw⟩ := complement_walk h
  have hs := span_eq_of_shared h hc
  have hz : k = 0 := by omega
  simpa only [farStart, hz, add_zero, Function.iterate_zero_apply] using hw 0

private theorem fence_eq {n : ℕ} {C E : K.Fence n} (h : C.dart = E.dart) : C = E := by
  cases C
  cases E
  congr

private theorem cast_crosscut {k x y : ℕ} {C : K.Fence k}
    {G : K.Fence (x + 1)} {E : K.Fence (y + 1)} (h : x = y)
    (he : (h.symm ▸ E : K.Fence (x + 1)) = G) (p : D → Prop)
    (hc : Fence.Crosscut C E) (hs : ∀ d, (C.OnSeam d ∧ E.OnSeam d) ↔ p d) :
    Fence.Crosscut C G ∧ ∀ d, (C.OnSeam d ∧ G.OnSeam d) ↔ p d := by
  subst x
  subst G
  exact ⟨hc, hs⟩

private theorem complement_crosscut (h : A.complement.Contains B) (hc : B.chord = K.reverse A.chord) :
    Fence.Crosscut A.fence B.fence ∧
      ∀ d, (A.fence.OnSeam d ∧ B.fence.OnSeam d) ↔ d = A.chord ∨ d = K.reverse A.chord := by
  have hlen := span_eq_of_shared h hc
  have hb : B.span = K.boundaryLength - A.span := by omega
  have hstart := shared_start h hc
  obtain ⟨C, E, hcut, hseam, hC₁, hC₂, hE₁, hE₂⟩ :=
    A.interiorPath.exists_fences Nat.one_pos A.outer A.span_lt
  have eC : C = A.fence := by
    apply fence_eq
    funext i
    by_cases hi : i.val < A.span
    · exact (hC₁ i hi).trans (A.arcDart_before i hi).symm
    · have hlast : i = Fin.last A.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst i
      exact (hC₂ _ (by simp)).trans A.arcDart_last.symm
  have eE : (hb.symm ▸ E : K.Fence (B.span + 1)) = B.fence := by
    subst eC
    have hDart (i : Fin (B.span + 1)) :
        (hb.symm ▸ E : K.Fence (B.span + 1)).dart i = E.dart (Fin.cast (congrArg (· + 1) hb) i) := by
      generalize B.span = b at hb i
      subst b
      rfl
    apply fence_eq
    funext i
    rw [hDart]
    change E.dart _ = B.arcDart i
    by_cases hi : i.val < B.span
    · rw [hE₁ _ (by simpa only [Fin.val_cast, ← hb] using hi), B.arcDart_before i hi, hstart]
      change (K.next^[A.span + i.val]) A.start = (K.next^[i.val]) ((K.next^[A.span]) A.start)
      rw [add_comm, Function.iterate_add_apply]
    · have hlast : i = Fin.last B.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [hlast, hE₂ _ (by simp [← hb]), B.arcDart_last, hc]
      rfl
  subst C
  refine cast_crosscut hb eE _ hcut (fun d => (hseam d).trans ?_)
  simp only [DirectedPath.UsesEdge, interiorPath, Set.range_const, Set.mem_singleton_iff]
  exact or_congr Iff.rfl ⟨fun h => (K.reverse_involutive d).symm.trans (congrArg K.reverse h),
    fun h => by rw [h, K.reverse_involutive]⟩

end

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {A B : K.ChordArc}
  (S : Fence.Side A.fence) (T : Fence.Side B.fence)

include T in
private theorem shared_of_keeps_chord_right (h : A.complement.Contains B) (hd : S.keeps B.chord) :
    B.chord = K.reverse A.chord := by
  obtain ⟨i, hi⟩ := (A.kept_boundary_iff S B.isChord.1).mp ⟨_, hd, rfl⟩
  obtain ⟨j, hj⟩ := (A.kept_boundary_iff S B.isChord.2.1).mp ⟨_, S.keeps_reverse _ hd, rfl⟩
  have ht : K.tail (A.fence.dart i) = K.tail (B.fence.dart (Fin.last B.span)) :=
    hi.trans (B.right_vertex T).symm
  have hu : K.tail (A.fence.dart j) = K.tail (B.fence.dart 0) :=
    hj.trans (B.left_vertex T).symm
  have hi' : i = 0 := Fin.ext (by
    change i.val = 0
    have hf := complement_tail_indices h i (Fin.last B.span) ht
    have := B.span_ge_two
    simp only [Fin.val_last] at hf
    omega)
  have hj' : j = Fin.last A.span := Fin.ext (by
    have hf := complement_tail_indices h j 0 hu
    have := B.span_ge_two
    simp only [Fin.val_zero, Fin.val_last] at *
    omega)
  apply K.unique_dart
  refine Prod.ext ?_ ?_
  · change K.tail B.chord = K.tail (K.reverse A.chord)
    rw [← hi, hi']
    exact A.left_vertex S
  · change K.tail (K.reverse B.chord) = K.tail (K.reverse (K.reverse A.chord))
    rw [K.reverse_involutive, ← hj, hj']
    exact A.right_vertex S

include S in
private theorem shared_of_keeps_chord_left (h : A.complement.Contains B) (hd : T.keeps A.chord) :
    B.chord = K.reverse A.chord := by
  obtain ⟨i, hi⟩ := (B.kept_boundary_iff T A.isChord.1).mp ⟨_, hd, rfl⟩
  obtain ⟨j, hj⟩ := (B.kept_boundary_iff T A.isChord.2.1).mp ⟨_, T.keeps_reverse _ hd, rfl⟩
  have ht : K.tail (A.fence.dart (Fin.last A.span)) = K.tail (B.fence.dart i) :=
    (A.right_vertex S).trans hi.symm
  have hu : K.tail (A.fence.dart 0) = K.tail (B.fence.dart j) :=
    (A.left_vertex S).trans hj.symm
  have hi' : i = 0 := Fin.ext (by
    change i.val = 0
    have hf := complement_tail_indices h (Fin.last A.span) i ht
    have := A.span_ge_two
    simp only [Fin.val_last] at hf
    omega)
  have hj' : j = Fin.last B.span := Fin.ext (by
    have hf := complement_tail_indices h 0 j hu
    have := A.span_ge_two
    simp only [Fin.val_zero, Fin.val_last] at *
    omega)
  apply K.unique_dart
  refine Prod.ext ?_ ?_
  · change K.tail B.chord = K.tail (K.reverse A.chord)
    rw [← hj, hj']
    exact (B.right_vertex T).symm
  · change K.tail (K.reverse B.chord) = K.tail (K.reverse (K.reverse A.chord))
    rw [K.reverse_involutive, ← hi, hi']
    exact (B.left_vertex T).symm

private theorem not_keeps_other_fence (h : A.complement.Contains B) (hc : B.chord ≠ K.reverse A.chord) :
    (∀ i, ¬ T.keeps (A.fence.dart i)) ∧ (∀ j, ¬ S.keeps (B.fence.dart j)) := by
  constructor
  · intro i hi
    by_cases hl : i.val < A.span
    · have hf := A.arcDart_face i hl
      have hi' := hi.resolve_left (fun ht => B.not_takes_outer T (hf ▸ ht))
      exact complement_no_common_outer h hf ⟨⟨i, rfl⟩, hi'⟩
    · have he : i = Fin.last A.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst i
      change T.keeps (A.arcDart (Fin.last A.span)) at hi
      rw [A.arcDart_last] at hi
      exact hc (shared_of_keeps_chord_left S T h hi)
  · intro i hi
    by_cases hl : i.val < B.span
    · have hf := B.arcDart_face i hl
      have hi' := hi.resolve_left (fun ht => A.not_takes_outer S (hf ▸ ht))
      exact complement_no_common_outer h hf ⟨hi', ⟨i, rfl⟩⟩
    · have he : i = Fin.last B.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst i
      change S.keeps (B.arcDart (Fin.last B.span)) at hi
      rw [B.arcDart_last] at hi
      exact hc (shared_of_keeps_chord_right S T h hi)

private theorem not_keeps_other_seam (h : A.complement.Contains B) (hc : B.chord ≠ K.reverse A.chord) :
    (∀ d, S.keeps d → ¬ B.fence.OnSeam d) ∧ (∀ d, T.keeps d → ¬ A.fence.OnSeam d) := by
  obtain ⟨hA, hB⟩ := not_keeps_other_fence S T h hc
  constructor
  · intro d hd hs
    rcases hs with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact hB i hd
    · exact hB i (hi.symm ▸ S.keeps_reverse d hd)
  · intro d hd hs
    rcases hs with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact hA i hd
    · exact hA i (hi.symm ▸ T.keeps_reverse d hd)

private theorem faces_disjoint_of_distinct (h : A.complement.Contains B)
    (hc : B.chord ≠ K.reverse A.chord) (f : Option F) :
    ¬ (S.takes f ∧ T.takes f) := by
  let L := A.piece S
  let selected (g : Option S.Faces) : Prop := ∃ x : S.Faces, g = some x ∧ T.takes x.val
  have he (d : S.Darts) : selected (L.face d) ↔ T.takes (K.face d.val) := by
    change selected (S.face d) ↔ _
    cases hf : S.face d with
    | none =>
      obtain ⟨i, hi⟩ := (S.face_none_iff d).mp hf
      refine iff_of_false (by simp [selected]) (fun ht => ?_)
      exact (not_keeps_other_fence S T h hc).1 i (hi.symm ▸ (Or.inl ht : T.keeps d.val))
    | some g =>
      have hg := (S.face_some_iff d g).mp hf
      simp [selected, hg]
  have hr (d : S.Darts) : selected (L.face d) ↔ selected (L.face (L.reverse d)) := by
    rw [he, he]
    change T.takes (K.face d.val) ↔ T.takes (K.face (K.reverse d.val))
    exact (T.takes_reverse_iff_of_off _ ((not_keeps_other_seam S T h hc).1 _ d.property)).symm
  have reach (g : Option S.Faces) : ¬ selected g := by
    induction L.rotationData.face_connected none g with
    | refl => simp [selected]
    | tail _ hab ih =>
      obtain ⟨d, hd, hd'⟩ := hab
      change L.face d = _ at hd
      change L.face (L.reverse d) = _ at hd'
      exact fun hg => ih ((hr d).mpr (hd' ▸ hg) |> (hd ▸ ·))
  rintro ⟨hf, ht⟩
  exact reach (some ⟨f, hf⟩) ⟨⟨f, hf⟩, rfl, ht⟩

private theorem darts_disjoint_of_distinct (h : A.complement.Contains B)
    (hc : B.chord ≠ K.reverse A.chord) (d : D) : ¬ (S.keeps d ∧ T.keeps d) := by
  have hf := not_keeps_other_fence S T h hc
  rintro ⟨hs | ⟨i, rfl⟩, ht⟩
  · rcases ht with ht | ⟨j, rfl⟩
    · exact faces_disjoint_of_distinct S T h hc _ ⟨hs, ht⟩
    · exact hf.2 j (Or.inl hs)
  · exact hf.1 i ht

private theorem pair_faces_disjoint (h : A.complement.Contains B) (f : Option F) :
    ¬ (S.takes f ∧ T.takes f) := by
  by_cases hc : B.chord = K.reverse A.chord
  · rcases f with _ | f
    · exact fun h' => A.not_takes_outer S h'.1
    · have H := (complement_crosscut h hc).1
      exact fun h' => (H.partition_faces S T f).mp h'.1 h'.2
  · exact faces_disjoint_of_distinct S T h hc f

/-- Every common vertex of the two pieces is one of their opposite chord ends. -/
private theorem pair_vertex_overlap (h : A.complement.Contains B) {x : V}
    (hS : S.keepsVertex x) (hT : T.keepsVertex x) :
    (A.vertex S 0).val = x ∧ (B.vertex T (Fin.last B.span)).val = x ∨
      (A.vertex S (Fin.last A.span)).val = x ∧ (B.vertex T 0).val = x := by
  have hOn : K.OnBoundary x := by
    by_cases hc : B.chord = K.reverse A.chord
    · obtain ⟨H, hs⟩ := complement_crosscut h hc
      obtain ⟨d, hd, ht, he⟩ := (H.keepsVertex_both S T (by have := A.span_ge_two; omega) x).mp ⟨hS, hT⟩
      exact A.range_tail_fence_subset (he ▸ A.fence.onSeam_tail_mem hd)
    · by_contra hn
      obtain ⟨d, hd, rfl⟩ := hT
      have hoff : K.tail d ∉ Set.range (K.tail ∘ A.fence.dart) :=
        fun he => hn (A.range_tail_fence_subset he)
      exact darts_disjoint_of_distinct S T h hc d ⟨S.keeps_of_off_fence d hS hoff, hd⟩
  obtain ⟨i, hi⟩ := (A.kept_boundary_iff S hOn).mp hS
  obtain ⟨j, hj⟩ := (B.kept_boundary_iff T hOn).mp hT
  obtain ⟨hi', hj'⟩ | ⟨hi', hj'⟩ := complement_tail_indices h i j (hi.trans hj.symm)
  · have he : i = Fin.last A.span := Fin.ext hi'
    have he' : j = 0 := Fin.ext hj'
    subst i
    subst j
    exact Or.inr ⟨hi, hj⟩
  · have he : i = 0 := Fin.ext hi'
    have he' : j = Fin.last B.span := Fin.ext hj'
    subst i
    subst j
    exact Or.inl ⟨hi, hj⟩

end

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} (A : K.ChordArc)
  (S : Fence.Side A.fence)

private noncomputable def faceSet : Finset F := Finset.univ.filter (fun f => S.takes (some f))

private theorem mem_faceSet (f : F) : f ∈ A.faceSet S ↔ S.takes (some f) := by
  simp [faceSet]

private theorem piece_size (f : S.Faces) (g : F) (hf : f.val = some g) :
    (A.piece S).size f = K.size g := by
  unfold Disk.size
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((S.face_some_iff d f).mp (Finset.mem_filter.mp hd).2).trans hf⟩
  · intro d hd
    have he := (Finset.mem_filter.mp hd).2.trans hf.symm
    let d' : S.Darts := ⟨d, Or.inl (he.symm ▸ f.property)⟩
    exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_some_iff d' f).mpr he⟩, rfl⟩

private theorem piece_surplus : (A.piece S).surplus = ∑ f ∈ A.faceSet S, (K.size f - 3) := by
  have h (f : S.Faces) : ∃ g : F, f.val = some g := by
    cases he : f.val with
    | none => exact (A.not_takes_outer S (he ▸ f.property)).elim
    | some g => exact ⟨g, rfl⟩
  unfold Disk.surplus
  refine Finset.sum_bij (fun f _ => (h f).choose) ?_ ?_ ?_ ?_
  · intro f _
    exact (A.mem_faceSet S _).mpr ((h f).choose_spec ▸ f.property)
  · intro f _ g _ he
    exact Subtype.ext ((h f).choose_spec.trans (he ▸ (h g).choose_spec.symm))
  · intro g hg
    let f : S.Faces := ⟨some g, (A.mem_faceSet S g).mp hg⟩
    exact ⟨f, Finset.mem_univ _, Option.some.inj (h f).choose_spec.symm⟩
  · intro f _
    rw [A.piece_size S f _ (h f).choose_spec]

variable {A} {B : K.ChordArc} (T : Fence.Side B.fence)

private theorem pair_face_budget (h : A.complement.Contains B) (U : Finset F)
    (hU : ∀ f ∈ U, ¬ S.takes (some f) ∧ ¬ T.takes (some f)) :
    (A.piece S).surplus + (B.piece T).surplus + ∑ f ∈ U, (K.size f - 3) ≤ K.surplus := by
  have hdis : Disjoint (A.faceSet S) (B.faceSet T) := by
    rw [Finset.disjoint_left]
    intro f hf hg
    exact pair_faces_disjoint S T h _ ⟨(A.mem_faceSet S f).mp hf, (B.mem_faceSet T f).mp hg⟩
  have hdis' : Disjoint (A.faceSet S ∪ B.faceSet T) U := by
    rw [Finset.disjoint_left]
    intro f hf hg
    obtain ⟨hS, hT⟩ := hU f hg
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hS ((A.mem_faceSet S f).mp hf)
    · exact hT ((B.mem_faceSet T f).mp hf)
  rw [A.piece_surplus S, B.piece_surplus T, ← Finset.sum_union hdis, ← Finset.sum_union hdis']
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} (A : K.ChordArc)
  (S : Fence.Side A.fence)

private theorem face_prev (d : D) : K.face (K.next.symm d) = K.face d := by
  rw [← K.face_next (K.next.symm d), K.next.apply_symm_apply]

/-- The outer dart entering the left endpoint from outside the arc. -/
private def farLast : D := K.next.symm A.start

private theorem farLast_outer : K.face A.farLast = none := (face_prev (K := K) A.start).trans A.outer

private theorem farLast_in_complement : A.farLast ∈ Set.range A.complement.fence.dart := by
  let j := A.complement.span - 1
  have hspan := A.complement.span_ge_two
  have hfull : A.span + A.complement.span = K.boundaryLength := by
    change A.span + (K.boundaryLength - A.span) = _
    have := A.span_lt
    omega
  refine ⟨⟨j, by omega⟩, ?_⟩
  change A.complement.arcDart _ = _
  rw [A.complement.arcDart_before _ (by change j < A.complement.span; omega)]
  apply K.next.injective
  change K.next ((K.next^[j]) ((K.next^[A.span]) A.start)) = K.next (K.next.symm A.start)
  rw [K.next.apply_symm_apply, ← Function.iterate_succ_apply' K.next j, ← Function.iterate_add_apply,
    show j + 1 + A.span = K.boundaryLength by dsimp [j]; omega, K.boundary_period _ A.outer]

private theorem farStart_in_complement : A.farStart ∈ Set.range A.complement.fence.dart := by
  refine ⟨0, ?_⟩
  change A.complement.arcDart 0 = _
  rw [A.complement.arcDart_before _ (by change 0 < A.complement.span; have := A.complement.span_ge_two; omega)]
  rfl

private theorem missing_rim (d : D) (hd : K.face d = none)
    (h : d ∈ Set.range A.complement.fence.dart) : ¬ S.keeps d := by
  intro h'
  exact complement_no_common_outer A.complement.contains_self hd
    ⟨h'.resolve_left (fun ht => A.not_takes_outer S (hd ▸ ht)), h⟩

private theorem missing_eq (x : S.Verts)
    (hfull : K.degree x.val = (A.piece S).degree x + 1)
    (d e : D) (hd : K.tail d = x.val) (he : K.tail e = x.val)
    (hd' : ¬ S.keeps d) (he' : ¬ S.keeps e) : d = e := by
  let Q := Finset.univ.filter (fun a => K.tail a = x.val ∧ ¬ S.keeps a)
  have hQ : Q.card = 1 := by
    rw [A.degree_filter S] at hfull
    change (Finset.univ.filter (fun a => K.tail a = x.val)).card = _ at hfull
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => K.tail a = x.val)) (p := fun a => S.keeps a)
    simp only [Finset.filter_filter] at h
    change _ + Q.card = _ at h
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hQ
  have one (b : D) (hb : K.tail b = x.val) (hnb : ¬ S.keeps b) : b = a :=
    Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hnb⟩)
  exact (one d hd hd').trans (one e he he').symm

private theorem far_face_steps (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4)
    (hl : (A.piece S).degree (A.vertex S 0) = 3)
    (hr : (A.piece S).degree (A.vertex S (Fin.last A.span)) = 3) :
    K.next A.chord = K.reverse A.farLast ∧ K.next.symm A.chord = K.reverse A.farStart := by
  have hnot : ¬ S.takes (K.face A.chord) := by
    rw [← A.arcDart_last]
    exact S.not_takes_forward (Fin.last A.span)
  have hno (d : D) (hf : K.face d = K.face A.chord) (hd : d ≠ A.chord) : ¬ S.keeps d := by
    rintro (ht | ⟨i, hi⟩)
    · exact hnot (hf ▸ ht)
    · by_cases h : i.val < A.span
      · exact A.isChord.2.2.1 (hf ▸ (hi ▸ A.arcDart_face i h))
      · have hi' : i = Fin.last A.span := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst i
        exact hd (hi.symm.trans A.arcDart_last)
  have hn : K.next A.chord ≠ A.chord := by
    intro h
    exact K.endpoints_ne A.chord ((congrArg K.tail h.symm).trans (K.facial_step _))
  have hp : K.next.symm A.chord ≠ A.chord := by
    intro h
    exact hn ((congrArg K.next h).symm.trans (K.next.apply_symm_apply _))
  have hleft := hdeg (A.vertex S 0).val (A.range_tail_fence_subset ⟨0, rfl⟩)
  have hright := hdeg (A.vertex S (Fin.last A.span)).val
    (A.range_tail_fence_subset ⟨Fin.last A.span, rfl⟩)
  constructor
  · apply A.missing_eq S (A.vertex S 0)
      (by rw [hleft, hl])
    · exact (K.facial_step _).trans (A.left_vertex S).symm
    · rw [← K.facial_step, farLast, K.next.apply_symm_apply, A.left_vertex S, A.head_chord]
    · exact hno _ (K.face_next _) hn
    · intro h
      have he := S.keeps_reverse _ h
      rw [K.reverse_involutive] at he
      exact A.missing_rim S _ A.farLast_outer A.farLast_in_complement he
  · suffices h : K.reverse (K.next.symm A.chord) = A.farStart by
      rw [← h, K.reverse_involutive]
    apply A.missing_eq S (A.vertex S (Fin.last A.span))
      (by rw [hright, hr])
    · rw [← K.facial_step, K.next.apply_symm_apply, A.right_vertex S]
    · exact A.tail_chord.symm.trans (A.right_vertex S).symm
    · intro h
      have he := S.keeps_reverse _ h
      rw [K.reverse_involutive] at he
      exact hno _ (face_prev (K := K) _) hp he
    · exact A.missing_rim S _ A.farStart_outer A.farStart_in_complement

private theorem degree_le_two_of_rot_cycle (a b : D)
    (h₁ : K.next (K.reverse a) = b) (h₂ : K.next (K.reverse b) = a) :
    K.degree (K.tail a) ≤ 2 := by
  let rot := K.next ∘ K.reverse
  have orbit (j : ℕ) : (rot^[j]) a = a ∨ (rot^[j]) a = b := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr ((congrArg rot h).trans h₁)
      · exact Or.inl ((congrArg rot h).trans h₂)
  have hs : (Finset.univ.filter (fun d => K.tail d = K.tail a)) ⊆ {a, b} := by
    intro d hd
    obtain ⟨j, rfl⟩ := K.vertex_orbit a d (Finset.mem_filter.mp hd).2.symm
    simpa using orbit j
  exact (Finset.card_le_card hs).trans (by
    by_cases h : a = b <;> simp [h, Finset.card_insert_of_notMem])

private theorem far_face_size (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4) (hreg : K.Regular)
    (hl : (A.piece S).degree (A.vertex S 0) = 3)
    (hr : (A.piece S).degree (A.vertex S (Fin.last A.span)) = 3)
    (f : F) (hf : K.face A.chord = some f) : 4 ≤ K.size f := by
  by_contra! hsmall
  have hsize : K.size f = 3 := by have := hreg.2 f; omega
  obtain ⟨hfirst, hlast⟩ := A.far_face_steps S hdeg hl hr
  have hp := (K.face_isCycleOn (some f)).pow_card_apply ((K.mem_faceDarts _ _).mpr hf)
  have hp' : (K.next^[3]) A.chord = A.chord := by
    rw [Equiv.Perm.coe_pow] at hp
    exact hsize ▸ hp
  have hstep : K.next (K.reverse A.farLast) = K.reverse A.farStart := by
    have hnext : K.next (K.next (K.next A.chord)) = A.chord := hp'
    have he : K.next (K.next A.chord) = K.next.symm A.chord := K.next.injective
      (hnext.trans (K.next.apply_symm_apply _).symm)
    rwa [hfirst, hlast] at he
  have hjoin : K.next A.farStart = A.farLast := by
    apply K.face_simple
    · rw [K.face_next, A.farStart_outer, A.farLast_outer]
    · rw [K.facial_step, ← hstep, K.facial_step, K.reverse_involutive]
  have hbound := degree_le_two_of_rot_cycle (K := K) A.farLast (K.reverse A.farStart)
    hstep (by rw [K.reverse_involutive]; exact hjoin)
  have hdeg' := hdeg (K.tail A.farLast) ⟨A.farLast, rfl, A.farLast_outer⟩
  omega

end

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {A B : K.ChordArc}
  (S : Fence.Side A.fence) (T : Fence.Side B.fence)

private theorem rim_eq_of_opposite_quad (h : A.complement.Contains B)
    (hc : B.chord ≠ K.reverse A.chord) (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4)
    (hAl : (A.piece S).degree (A.vertex S 0) = 3)
    (hAr : (A.piece S).degree (A.vertex S (Fin.last A.span)) = 3)
    (hBl : (B.piece T).degree (B.vertex T 0) = 3)
    (hBr : (B.piece T).degree (B.vertex T (Fin.last B.span)) = 3)
    (f : F) (hfA : K.face A.chord = some f) (hfB : K.face B.chord = some f)
    (hquad : K.size f = 4) : K.boundaryLength = A.span + B.span + 2 := by
  obtain ⟨hA₁, hA₂⟩ := A.far_face_steps S hdeg hAl hAr
  obtain ⟨hB₁, hB₂⟩ := B.far_face_steps T hdeg hBl hBr
  have cyc := K.face_isCycleOn (some f)
  have hmemA := (K.mem_faceDarts _ _).mpr hfA
  have hmemB := (K.mem_faceDarts _ _).mpr hfB
  have period : (K.next^[4]) A.chord = A.chord := by
    have hp := cyc.pow_card_apply hmemA
    rw [Equiv.Perm.coe_pow] at hp
    exact hquad ▸ hp
  have hpred : (K.next^[3]) A.chord = K.next.symm A.chord := by
    apply K.next.injective
    rw [K.next.apply_symm_apply, ← Function.iterate_succ_apply' K.next 3]
    exact period
  obtain ⟨i, hi, he⟩ := cyc.exists_pow_eq hmemA hmemB
  rw [Equiv.Perm.coe_pow] at he
  have hi' : i < 4 := hquad ▸ hi
  have hch : (K.next^[2]) A.chord = B.chord := by
    interval_cases i
    · have he' : A.chord = B.chord := he
      exact (hc (shared_of_keeps_chord_right S T h (he' ▸
        (Or.inr ⟨Fin.last A.span, A.arcDart_last⟩ : S.keeps A.chord)))).elim
    · have he' : K.next A.chord = B.chord := he
      have hr := congrArg K.reverse (he'.symm.trans hA₁)
      rw [K.reverse_involutive] at hr
      exact (B.isChord.2.2.2 (hr ▸ A.farLast_outer)).elim
    · exact he
    · have hr := congrArg K.reverse (he.symm.trans (hpred.trans hA₂))
      rw [K.reverse_involutive] at hr
      exact (B.isChord.2.2.2 (hr ▸ A.farStart_outer)).elim
  have hnB : K.next B.chord = K.next.symm A.chord := by
    rw [← hch, ← Function.iterate_succ_apply' K.next 2]
    exact hpred
  have hnA : K.next A.chord = K.next.symm B.chord := by
    apply K.next.injective
    rw [K.next.apply_symm_apply]
    exact hch
  have hstart : B.start = K.next A.farStart := by
    have he := K.reverse.injective (hB₁.symm.trans (hnB.trans hA₂))
    have hb : K.next.symm B.start = A.farStart := he
    rw [← hb, K.next.apply_symm_apply]
  have hend : B.farStart = K.next.symm A.start := K.reverse.injective (hB₂.symm.trans (hnA.symm.trans hA₁))
  obtain ⟨j, hj, hw⟩ := complement_walk h
  have hspanB := B.span_ge_two
  have hspanA := A.span_succ_lt
  have hstart' : (K.next^[A.span + j]) A.start = (K.next^[A.span + 1]) A.start := by
    simpa only [Function.iterate_zero_apply, add_zero, Function.iterate_succ_apply', farStart]
      using (hw 0).symm.trans hstart
  have hj' : j = 1 := by
    have he := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨A.span + j, by omega⟩) (a₂ := ⟨A.span + 1, hspanA⟩) (congrArg K.tail hstart')
    have hv : A.span + j = A.span + 1 := congrArg Fin.val he
    omega
  have he : (K.next^[A.span + j + B.span]) A.start = (K.next^[K.boundaryLength - 1]) A.start := by
    rw [← hw]
    apply K.next.injective
    change K.next B.farStart = _
    rw [hend, K.next.apply_symm_apply, ← Function.iterate_succ_apply' K.next (K.boundaryLength - 1),
      show (K.boundaryLength - 1).succ = K.boundaryLength by omega, K.boundary_period _ A.outer]
  have halt : A.span + j + B.span < K.boundaryLength := by
    by_contra! hn
    rw [show A.span + j + B.span = K.boundaryLength by omega, K.boundary_period _ A.outer] at he
    have hx := K.boundary_tail_inj A.start A.outer
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨K.boundaryLength - 1, by omega⟩) (congrArg K.tail he)
    have hv : 0 = K.boundaryLength - 1 := congrArg Fin.val hx
    omega
  have hv := K.boundary_tail_inj A.start A.outer
    (a₁ := ⟨A.span + j + B.span, halt⟩) (a₂ := ⟨K.boundaryLength - 1, by omega⟩) (congrArg K.tail he)
  have hm : A.span + j + B.span = K.boundaryLength - 1 := congrArg Fin.val hv
  omega

end

section

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} (A : K.ChordArc) (S : Fence.Side A.fence)

private theorem piece_rimEdge :
    Hand.RimEdge (A.piece S) (A.vertex S 0) (A.vertex S (Fin.last A.span)) := by
  right
  refine ⟨S.fenceDart (Fin.last A.span), (S.face_none_iff _).mpr ⟨_, rfl⟩, rfl, ?_⟩
  apply Subtype.ext
  change K.tail (K.reverse (A.arcDart (Fin.last A.span))) = (A.vertex S 0).val
  rw [A.arcDart_last, A.left_vertex S]

private theorem piece_end_ne : A.vertex S 0 ≠ A.vertex S (Fin.last A.span) := by
  intro h
  have ht := congrArg Subtype.val h
  rw [A.left_vertex S, A.right_vertex S] at ht
  exact K.endpoints_ne A.chord ht.symm

private theorem piece_nonend_degree (x : S.Verts) (hx : (A.piece S).OnBoundary x)
    (hl : x ≠ A.vertex S 0) (hr : x ≠ A.vertex S (Fin.last A.span)) :
    (A.piece S).degree x = K.degree x.val ∧ K.OnBoundary x.val := by
  obtain ⟨i, rfl⟩ := (A.boundary_iff S x).mp hx
  refine ⟨A.degree_nonend S i ?_ ?_, A.range_tail_fence_subset ⟨i, rfl⟩⟩
  · by_contra! hi
    exact hl (congrArg (A.vertex S) (Fin.ext (by omega : i.val = 0)))
  · by_contra! hi
    have hv := i.isLt
    exact hr (congrArg (A.vertex S) (Fin.ext (by simpa only [Fin.val_last] using
      (show i.val = A.span by omega))))

private theorem piece_interior_off_boundary {x : S.Verts}
    (hx : x ∈ (A.piece S).interiorVertices) : ¬ K.OnBoundary x.val := by
  intro h
  obtain ⟨i, hi⟩ := (A.kept_boundary_iff S h).mp x.property
  exact ((A.piece S).mem_interiorVertices x).mp hx
    ((A.boundary_iff S x).mpr ⟨i, Subtype.ext hi⟩)

private theorem pair_interior_bound {B : K.ChordArc} (T : Fence.Side B.fence)
    (h : A.complement.Contains B) :
    (A.piece S).interiorVertices.card + (B.piece T).interiorVertices.card ≤
      K.interiorVertices.card := by
  let I := (A.piece S).interiorVertices.map (Function.Embedding.subtype S.keepsVertex)
  let J := (B.piece T).interiorVertices.map (Function.Embedding.subtype T.keepsVertex)
  have hsub : I ∪ J ⊆ K.interiorVertices := by
    intro x hx
    apply (K.mem_interiorVertices x).mpr
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact A.piece_interior_off_boundary S hv
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact B.piece_interior_off_boundary T hv
  have hdis : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hy
    have hw' : w.val = v.val := hw
    rcases pair_vertex_overlap S T h v.property (hw' ▸ w.property) with he | he
    · exact A.piece_interior_off_boundary S hv
        (he.1 ▸ A.range_tail_fence_subset ⟨0, rfl⟩)
    · exact A.piece_interior_off_boundary S hv
        (he.1 ▸ A.range_tail_fence_subset ⟨Fin.last A.span, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map] at hcard

private theorem piece_six (six : Hand.LeafSix) (hreg : K.Regular) (hprop : K.Proper)
    (hext : A.IsExtreme) (hdeg : ∀ u, K.OnBoundary u → 4 ≤ K.degree u) :
    6 ≤ (A.piece S).interiorVertices.card := by
  apply six S.Verts S.Darts S.Faces (A.piece S) (A.piece_regular S hreg)
    (A.piece_proper S hprop) (A.piece_tagSafe_of_extreme S hext)
    (by rw [A.piece_boundaryLength S]; have := A.span_ge_two; omega)
    _ _ (A.piece_rimEdge S)
  intro x hx hl hr
  obtain ⟨he, hb⟩ := A.piece_nonend_degree S x hx hl hr
  rw [he]
  exact hdeg x.val hb

private theorem piece_bounds (rim : Hand.LeafRimBound) (hreg : K.Regular)
    (hprop : K.Proper) (hext : A.IsExtreme) (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4)
    (h6 : (A.piece S).interiorVertices.card = 6) :
    (A.span + 1 ≤ 7) ∧
      ((A.piece S).degree (A.vertex S 0) = 3 →
        (A.piece S).degree (A.vertex S (Fin.last A.span)) = 3 → A.span + 1 ≤ 6) := by
  have hb := rim S.Verts S.Darts S.Faces (A.piece S) (A.piece_regular S hreg)
    (A.piece_proper S hprop) (A.piece_tagSafe_of_extreme S hext)
    (by rw [A.piece_boundaryLength S]; have := A.span_ge_two; omega)
    _ _ (A.piece_rimEdge S) (fun x hx hl hr => by
      obtain ⟨he, hb⟩ := A.piece_nonend_degree S x hx hl hr
      rw [he, hdeg x.val hb]) h6
  rwa [A.piece_boundaryLength S] at hb

private theorem piece_types (hreg : K.Regular) (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4)
    (h6 : (A.piece S).interiorVertices.card = 6) :
    ((A.piece S).degree (A.vertex S 0) = 3 ∧
      (A.piece S).degree (A.vertex S (Fin.last A.span)) = 3 ∧ (A.piece S).surplus = 1) ∨
    ((A.piece S).degree (A.vertex S 0) = 2 ∧
      (A.piece S).degree (A.vertex S (Fin.last A.span)) = 2 ∧ (A.piece S).surplus = 2) := by
  have hl := A.degree_left_lt S
  have hr := A.degree_right_lt S
  rw [hdeg (A.vertex S 0).val (A.range_tail_fence_subset ⟨0, rfl⟩)] at hl
  rw [hdeg (A.vertex S (Fin.last A.span)).val
    (A.range_tail_fence_subset ⟨Fin.last A.span, rfl⟩)] at hr
  exact Hand.leaf_types_of_six (A.piece S) (A.piece_regular S hreg) h6 (A.piece_end_ne S)
    ((A.boundary_iff S _).mpr ⟨0, rfl⟩) ((A.boundary_iff S _).mpr ⟨Fin.last A.span, rfl⟩)
    (fun x hx hxl hxr =>
      let ⟨he, hb⟩ := A.piece_nonend_degree S x hx hxl hxr
      he.trans (hdeg _ hb))
    (A.boundary_degree_ge_two S _) (by omega)
    (A.boundary_degree_ge_two S _) (by omega)

end

private theorem chorded_boundary_bound {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
    (K : Disk V D F) (six : Hand.LeafSix) (rim : Hand.LeafRimBound)
    (hreg : K.Regular) (hprop : K.Proper)
    (hdeg : ∀ u, K.OnBoundary u → K.degree u = 4 ∨ K.degree u = 5)
    (hΔ : K.surplus + (K.boundaryOfDegree 5).card ≤ 3)
    (hch : ¬ Hand.Chordless K) : K.boundaryLength ≤ 12 := by
  have hchord : ∃ d, K.IsChord d := by
    by_contra! hn
    apply hch
    intro d hl hr
    by_contra! hf
    exact hn d ⟨of_decide_eq_true hl, of_decide_eq_true hr, hf.1, hf.2⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_extreme_pair hchord
  obtain ⟨S⟩ := A.fence.exists_cut (by have := A.span_ge_two; omega)
  obtain ⟨T⟩ := B.fence.exists_cut (by have := B.span_ge_two; omega)
  have hdeg₄ (u : V) (hu : K.OnBoundary u) : 4 ≤ K.degree u := by
    rcases hdeg u hu with h | h <;> omega
  have hA₆ := A.piece_six S six hreg hprop hA hdeg₄
  have hB₆ := B.piece_six T six hreg hprop hB hdeg₄
  have hp := A.pair_interior_bound S T hAB
  have he := K.euler_interior_add_four_mul_boundary hreg
  obtain ⟨hlen, hsum⟩ := K.boundaryLength_eq_four_add_five hdeg
  have hAeq : (A.piece S).interiorVertices.card = 6 := by omega
  have hBeq : (B.piece T).interiorVertices.card = 6 := by omega
  have hmarks : (K.boundaryOfDegree 5).card = 0 := by omega
  have hzero := Finset.card_eq_zero.mp hmarks
  have hdeg' (u : V) (hu : K.OnBoundary u) : K.degree u = 4 := by
    rcases hdeg u hu with h | h
    · exact h
    · have hm : u ∈ K.boundaryOfDegree 5 := by
        simp [Disk.boundaryOfDegree, hu, h]
      rw [hzero] at hm
      exact (Finset.notMem_empty _ hm).elim
  have hArim := A.piece_bounds S rim hreg hprop hA hdeg' hAeq
  have hBrim := B.piece_bounds T rim hreg hprop hB hdeg' hBeq
  have htA := A.piece_types S hreg hdeg' hAeq
  have htB := B.piece_types T hreg hdeg' hBeq
  have hcost := pair_face_budget S T hAB ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at hcost
  by_cases hc : B.chord = K.reverse A.chord
  · have hm := span_eq_of_shared hAB hc
    rcases htA with ⟨hl, hr, hs⟩ | ⟨_, _, hs⟩
    · have := hArim.2 hl hr
      have := hBrim.1
      omega
    · rcases htB with ⟨hl, hr, hs'⟩ | ⟨_, _, hs'⟩
      · have := hBrim.2 hl hr
        have := hArim.1
        omega
      · omega
  · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp A.isChord.2.2.1
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp B.isChord.2.2.1
    have hAfar : ¬ S.takes (some f) ∧ ¬ T.takes (some f) := by
      rw [← hf, ← A.arcDart_last]
      exact ⟨S.not_takes_forward _, fun ht => (not_keeps_other_fence S T hAB hc).1 _ (Or.inl ht)⟩
    have hBfar : ¬ S.takes (some g) ∧ ¬ T.takes (some g) := by
      rw [← hg, ← B.arcDart_last]
      exact ⟨fun ht => (not_keeps_other_fence S T hAB hc).2 _ (Or.inl ht), T.not_takes_forward _⟩
    have hfCost := pair_face_budget S T hAB {f} (by simpa using hAfar)
    have hgCost := pair_face_budget S T hAB {g} (by simpa using hBfar)
    simp only [Finset.sum_singleton] at hfCost hgCost
    rcases htA with ⟨hAl, hAr, hAs⟩ | ⟨_, _, hAs⟩ <;>
      rcases htB with ⟨hBl, hBr, hBs⟩ | ⟨_, _, hBs⟩
    · have hFa := A.far_face_size S hdeg' hreg hAl hAr f hf
      have hFb := B.far_face_size T hdeg' hreg hBl hBr g hg
      have heg : f = g := by
        by_contra hn
        have hboth := pair_face_budget S T hAB {f, g} (by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          exact ha.elim (fun e => e.symm ▸ hAfar) (fun e => e.symm ▸ hBfar))
        rw [Finset.sum_insert (by simpa using hn), Finset.sum_singleton] at hboth
        omega
      have hquad := rim_eq_of_opposite_quad S T hAB hc hdeg' hAl hAr hBl hBr
        f hf (heg.symm ▸ hg) (by omega)
      have := hArim.2 hAl hAr
      have := hBrim.2 hBl hBr
      omega
    · have := A.far_face_size S hdeg' hreg hAl hAr f hf
      omega
    · have := B.far_face_size T hdeg' hreg hBl hBr g hg
      omega
    · omega

end Pentagulation.LowerBridge.Disk.ChordArc

namespace Pentagulation.Hand

open LowerBridge

/-- The chorded case follows from the two local leaf bounds. -/
theorem chordedReduction : ChordedReduction := by
  intro six rim V D F _ _ _ dv dd df K hreg hprop hdeg hΔ hch
  have hv : dv = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hd : dd = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hf : df = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dv
  subst dd
  subst df
  classical
  have hb := Disk.ChordArc.chorded_boundary_bound K six rim hreg hprop hdeg hΔ hch
  obtain ⟨hlen, -⟩ := K.boundaryLength_eq_four_add_five hdeg
  omega

end Pentagulation.Hand
