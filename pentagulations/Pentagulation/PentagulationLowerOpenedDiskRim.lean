import Pentagulation.PentagulationLowerOpenedDiskDual

/-!
# Oriented rim of the opened fan

Each rim pentagon has one dart leaving the marked vertices and one entering
them. In the dual these darts direct the rim graph around a single cycle.
-/

namespace Pentagulation.SphereMap

open LowerBridge

variable {n p v : ℕ} (M : SphereMap n p v)

def LeavesMarked (d : Dart n p) : Prop :=
  M.OnMarked (M.tail d) ∧ ¬ M.OnMarked (M.tail (M.reverse d))

private theorem turns_of_consecutive : ∀ s : Finset (Fin 5), 0 < s.card → s.card ≤ 2 →
    (∀ i j : Fin 5, i ∈ s → j ∈ s → i ≠ j → finRotate 5 i = j ∨ finRotate 5 j = i) →
    (∃! j : Fin 5, j ∈ s ∧ finRotate 5 j ∉ s) ∧
    (∃! j : Fin 5, j ∉ s ∧ finRotate 5 j ∈ s) := by
  simp only [ExistsUnique]
  decide

open scoped Classical

private theorem rim_turns (hc : ThreeConnected M.graph) (hn : 0 < n)
    {f : Fin p} (hf : f ∈ M.rimPentagons) :
    (∃! j : Fin 5, M.LeavesMarked (Sum.inr (f, j))) ∧
    (∃! j : Fin 5, M.LeavesMarked (M.reverse (Sum.inr (f, j)))) := by
  have h := turns_of_consecutive (M.rimCorners f)
    (by simpa [rimPentagons] using hf) (M.card_rimCorners_le_two hc hn f) (by
      intro i j hi hj hij
      obtain ⟨a, ha⟩ := M.mem_rimCorners.mp hi
      obtain ⟨b, hb⟩ := M.mem_rimCorners.mp hj
      exact (M.boundary_contact hc hn hij ha hb).1.imp
        (fun h => congrArg Prod.snd (Sum.inr.inj h)) (fun h => congrArg Prod.snd (Sum.inr.inj h)))
  have ht (j : Fin 5) := M.tail_faceNext (Sum.inr (f, j))
  have him (j : Fin 5) : M.tail (Sum.inr (f, finRotate 5 j)) =
      M.tail (M.reverse (Sum.inr (f, j))) := ht j
  constructor
  · obtain ⟨j, hj, huniq⟩ := h.1
    have he (l : Fin 5) : (l ∈ M.rimCorners f ∧ finRotate 5 l ∉ M.rimCorners f) ↔
        M.LeavesMarked (Sum.inr (f, l)) := by
      rw [LeavesMarked, ← him]
      exact and_congr M.mem_rimCorners (not_congr M.mem_rimCorners)
    exact ⟨j, (he j).mp hj, fun l hl => huniq l ((he l).mpr hl)⟩
  · obtain ⟨j, hj, huniq⟩ := h.2
    have he (l : Fin 5) : (l ∉ M.rimCorners f ∧ finRotate 5 l ∈ M.rimCorners f) ↔
        M.LeavesMarked (M.reverse (Sum.inr (f, l))) := by
      rw [LeavesMarked, M.reverse_reverse, ← him, and_comm]
      exact and_congr M.mem_rimCorners (not_congr M.mem_rimCorners)
    exact ⟨j, (he j).mp hj, fun l hl => huniq l ((he l).mpr hl)⟩

theorem face_eq_none_not_rim (d : Dart n p) (h : dartFace d = none) :
    M.OnMarked (M.tail d) ∧ M.OnMarked (M.tail (M.reverse d)) := by
  cases d with
  | inl i => exact ⟨⟨i, rfl⟩, ⟨finRotate n i, (M.tail_faceNext (Sum.inl i)).symm⟩⟩
  | inr ij => simp [dartFace] at h

theorem rim_dart_face (d : Dart n p)
    (hd : M.LeavesMarked d ∨ M.LeavesMarked (M.reverse d)) :
    ∃ f : ↥M.rimPentagons, dartFace d = some f.val := by
  have hside : M.OnMarked (M.tail d) ∨ M.OnMarked (M.tail (M.reverse d)) := by
    rcases hd with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases d with i | ⟨f, j⟩
  · have h := M.face_eq_none_not_rim (Sum.inl i) rfl
    rcases hd with hd | hd
    · exact (hd.2 h.2).elim
    · exact (hd.2 (by simpa only [M.reverse_reverse] using h.1)).elim
  · have hf : f ∈ M.rimPentagons := by
      have hp : 0 < (M.rimCorners f).card := by
        apply Finset.card_pos.mpr
        rcases hside with h | h
        · exact ⟨j, M.mem_rimCorners.mpr h⟩
        · have hh : M.tail (Sum.inr (f, finRotate 5 j)) =
              M.tail (M.reverse (Sum.inr (f, j))) := M.tail_faceNext (Sum.inr (f, j))
          exact ⟨finRotate 5 j, M.mem_rimCorners.mpr (hh ▸ h)⟩
      simpa [rimPentagons] using hp
    exact ⟨⟨f, hf⟩, rfl⟩

private theorem rim_dart_reverse_face (d : Dart n p) (hd : M.LeavesMarked d) :
    ∃ f : ↥M.rimPentagons, dartFace (M.reverse d) = some f.val :=
  M.rim_dart_face _ (Or.inr (by rwa [M.reverse_reverse]))

noncomputable def rimOut (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (f : ↥M.rimPentagons) : Dart n p :=
  Sum.inr (f.val, (M.rim_turns hc (by omega) f.property).1.exists.choose)

@[simp] theorem rimOut_face (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (f : ↥M.rimPentagons) : dartFace (M.rimOut hc hn f) = some f.val := rfl

theorem rimOut_leaves (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (f : ↥M.rimPentagons) :
    M.LeavesMarked (M.rimOut hc hn f) :=
  (M.rim_turns hc (by omega) f.property).1.exists.choose_spec

theorem eq_rimOut (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    {d : Dart n p} {f : ↥M.rimPentagons} (hf : dartFace d = some f.val)
    (h : M.LeavesMarked d) : d = M.rimOut hc hn f := by
  rcases d with i | ⟨g, j⟩
  · simp [dartFace] at hf
  · have he : g = f.val := Option.some.inj hf
    subst g
    obtain ⟨q, _, hq⟩ := (M.rim_turns hc (by omega) f.property).1
    exact congrArg (fun j => Sum.inr (f.val, j))
      ((hq j h).trans (hq _ (M.rimOut_leaves hc hn f)).symm)

noncomputable def rimStep (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (f : ↥M.rimPentagons) : ↥M.rimPentagons :=
  (M.rim_dart_reverse_face _ (M.rimOut_leaves hc hn f)).choose

theorem rimStep_face (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (f : ↥M.rimPentagons) :
    dartFace (M.reverse (M.rimOut hc hn f)) = some (M.rimStep hc hn f).val :=
  (M.rim_dart_reverse_face _ (M.rimOut_leaves hc hn f)).choose_spec

private theorem rim_in_unique (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (f : ↥M.rimPentagons) {d e : Dart n p} (hd : dartFace d = some f.val)
    (he : dartFace e = some f.val) (hd' : M.LeavesMarked (M.reverse d))
    (he' : M.LeavesMarked (M.reverse e)) : d = e := by
  rcases d with i | ⟨g, i⟩ <;> rcases e with j | ⟨g', j⟩
  · simp [dartFace] at hd
  · simp [dartFace] at hd
  · simp [dartFace] at he
  · have hg : g = f.val := Option.some.inj hd
    have hg' : g' = f.val := Option.some.inj he
    subst g g'
    obtain ⟨q, _, hq⟩ := (M.rim_turns hc (by omega) f.property).2
    exact congrArg (fun j => Sum.inr (f.val, j)) ((hq i hd').trans (hq j he').symm)

private theorem rimStep_injective (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    Function.Injective (M.rimStep hc hn) := by
  intro f g h
  have hd := M.rimStep_face hc hn f
  have he := M.rimStep_face hc hn g
  rw [← h] at he
  have heq := M.rim_in_unique hc hn _ hd he (by
    rw [M.reverse_reverse]; exact M.rimOut_leaves hc hn f) (by
    rw [M.reverse_reverse]; exact M.rimOut_leaves hc hn g)
  have hout := M.reverse.injective heq
  exact Subtype.ext (Option.some.inj (by simpa only [M.rimOut_face] using congrArg dartFace hout))

noncomputable def rimRotation (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    Equiv.Perm ↥M.rimPentagons :=
  Equiv.ofBijective (M.rimStep hc hn)
    ⟨M.rimStep_injective hc hn, Finite.injective_iff_surjective.mp (M.rimStep_injective hc hn)⟩

theorem rimRotation_adj_iff (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (f g : ↥M.rimPentagons) :
    (M.openedRim hn).Adj f g ↔ M.rimRotation hc hn f = g ∨ M.rimRotation hc hn g = f := by
  constructor
  · rintro ⟨d, hd, hd', hf | hg⟩
    · have hu : ¬ M.OnMarked (M.tail (M.reverse d)) := by
        intro hu
        rcases M.dartFace_eq_none_of_marked_endpoints hc (by omega) hf hu with h | h
        · rw [hd] at h; simp at h
        · rw [hd'] at h; simp at h
      left
      apply Subtype.ext
      apply Option.some.inj
      change some (M.rimStep hc hn f).val = some g.val
      rw [← M.rimStep_face hc hn f, ← M.eq_rimOut hc hn hd ⟨hf, hu⟩]
      exact hd'
    · have hu : ¬ M.OnMarked (M.tail d) := by
        intro hu
        rcases M.dartFace_eq_none_of_marked_endpoints hc (by omega) hu hg with h | h
        · rw [hd] at h; simp at h
        · rw [hd'] at h; simp at h
      have ht : dartFace (M.reverse (M.reverse d)) = some f.val := by rwa [M.reverse_reverse]
      have hleave : M.LeavesMarked (M.reverse d) := ⟨hg, by rwa [M.reverse_reverse]⟩
      right
      apply Subtype.ext
      apply Option.some.inj
      change some (M.rimStep hc hn g).val = some f.val
      rw [← M.rimStep_face hc hn g, ← M.eq_rimOut hc hn hd' hleave]
      exact ht
  · rintro (h | h)
    · change (M.rimStep hc hn f) = g at h
      exact ⟨M.rimOut hc hn f, rfl, h ▸ M.rimStep_face hc hn f,
        Or.inl (M.rimOut_leaves hc hn f).1⟩
    · change (M.rimStep hc hn g) = f at h
      exact SimpleGraph.Adj.symm (G := M.openedRim hn) ⟨M.rimOut hc hn g, rfl, h ▸ M.rimStep_face hc hn g,
        Or.inl (M.rimOut_leaves hc hn g).1⟩

theorem rimRotation_cycle (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    (M.rimRotation hc hn).IsCycleOn (Set.univ : Set ↥M.rimPentagons) := by
  let r := M.rimRotation hc hn
  refine ⟨⟨fun _ _ => Set.mem_univ _, r.injective.injOn, ?_⟩, ?_⟩
  · intro y _
    exact ⟨r.symm y, Set.mem_univ _, r.apply_symm_apply _⟩
  · intro f hf g hg
    obtain ⟨w⟩ := (M.openedRim_connected hc hn).preconnected f g
    clear hf hg
    induction w with
    | nil => exact Equiv.Perm.SameCycle.rfl
    | cons h _ ih =>
      have he := (M.rimRotation_adj_iff hc hn _ _).mp h
      exact (he.elim (fun e => ⟨1, by simpa using e⟩)
        (fun e => (show r.SameCycle _ _ from ⟨1, by simpa using e⟩).symm)).trans ih

end Pentagulation.SphereMap
