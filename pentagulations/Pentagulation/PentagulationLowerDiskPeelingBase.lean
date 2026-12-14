import Pentagulation.PentagulationLowerDiskProfile
import Pentagulation.PentagulationLowerLeafArc

/-!
# The single-edge case of peeling soundness

A simple outer orbit of length two contains opposite orientations of one
edge. The vertex orbit and connectedness exclude any further darts.
-/

namespace Pentagulation.LowerBridge.Disk

open LowerProfiles
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Disk V D F)

omit [DecidableEq V] in
theorem next_eq_reverse_of_boundaryLength_two (h : K.boundaryLength = 2)
    (d : D) (hd : K.face d = none) : K.next d = K.reverse d := by
  have hperiod := K.boundary_period d hd
  rw [h] at hperiod
  have he : K.next (K.next d) = d := by
    simpa only [Function.iterate_succ_apply' K.next, Function.iterate_zero_apply] using hperiod
  apply K.unique_dart
  refine Prod.ext (K.facial_step d) ?_
  change K.tail (K.reverse (K.next d)) = K.tail (K.reverse (K.reverse d))
  rw [K.reverse_involutive, ← K.facial_step (K.next d), he]

omit [DecidableEq V] in
theorem eq_of_same_tail_outer_two (h : K.boundaryLength = 2)
    (d : D) (hd : K.face d = none) (e : D) (he : K.tail e = K.tail d) : e = d := by
  have hnext := K.next_eq_reverse_of_boundaryLength_two h d hd
  have hr : K.face (K.reverse d) = none := by rw [← hnext, K.face_next, hd]
  have hf : (K.next ∘ K.reverse) d = d := by
    rw [Function.comp_apply, K.next_eq_reverse_of_boundaryLength_two h _ hr, K.reverse_involutive]
  obtain ⟨k, hk⟩ := K.vertex_orbit d e he.symm
  exact hk.symm.trans (Function.IsFixedPt.iterate hf k)

theorem degree_of_boundaryLength_two (h : K.boundaryLength = 2)
    (d : D) (hd : K.face d = none) : K.degree (K.tail d) = 1 := by
  have he : (Finset.univ.filter fun e => K.tail e = K.tail d) = {d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨K.eq_of_same_tail_outer_two h d hd e, fun h => congrArg K.tail h⟩
  unfold degree
  rw [he, Finset.card_singleton]

omit [DecidableEq V] in
theorem all_darts_outer_of_boundaryLength_two (h : K.boundaryLength = 2) (e : D) : K.face e = none := by
  obtain ⟨d, hd⟩ := K.outer_nonempty
  have hr : K.face (K.reverse d) = none := by
    rw [← K.next_eq_reverse_of_boundaryLength_two h d hd, K.face_next, hd]
  have hreach {u : V} (hw : Relation.ReflTransGen
      (fun x y => ∃ a, K.tail a = x ∧ K.tail (K.reverse a) = y) (K.tail d) u) :
      u = K.tail d ∨ u = K.tail (K.reverse d) := by
    induction hw with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      obtain ⟨a, ha, ha'⟩ := hadj
      rcases ih with h₁ | h₂
      · rw [K.eq_of_same_tail_outer_two h d hd a (ha.trans h₁)] at ha'
        exact Or.inr ha'.symm
      · rw [K.eq_of_same_tail_outer_two h (K.reverse d) hr a (ha.trans h₂),
          K.reverse_involutive] at ha'
        exact Or.inl ha'.symm
  rcases hreach (K.connected (K.tail d) (K.tail e)) with he | he
  · exact (K.eq_of_same_tail_outer_two h d hd e he).symm ▸ hd
  · exact (K.eq_of_same_tail_outer_two h (K.reverse d) hr e he).symm ▸ hr

/-- The two-dart case of `PeelingSound`. -/
theorem search_of_boundaryLength_two (h : K.boundaryLength = 2) (tag : V → Bool)
    (d : D) (hd : K.face d = none) {depth : ℕ} (hdepth : 0 < depth) :
    search depth ⟨K.boundaryWord tag d, K.surplus⟩ = true := by
  have hf : IsEmpty F := ⟨fun f => by
    obtain ⟨e, he⟩ := K.face_surjective f
    exact Option.some_ne_none _ (he.symm.trans (K.all_darts_outer_of_boundaryLength_two h e))⟩
  have hsurplus : K.surplus = 0 := by
    let := hf
    simp [Disk.surplus]
  have hdeg₀ := K.degree_of_boundaryLength_two h d hd
  have hdeg₁ := K.degree_of_boundaryLength_two h (K.next d) ((K.face_next d).trans hd)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdepth.ne'
  have he : (⟨K.boundaryWord tag d, K.surplus⟩ : Profile).edge = true := by
    simp only [Profile.edge, hsurplus, beq_self_eq_true, Disk.boundaryWord, h]
    change (([2 * K.degree (K.tail d) + if tag (K.tail d) then 1 else 0,
      2 * K.degree (K.tail (K.next d)) + if tag (K.tail (K.next d)) then 1 else 0]).all
      (fun a => a / 2 == 1)) = true
    rw [hdeg₀, hdeg₁]
    cases tag (K.tail d) <;> cases tag (K.tail (K.next d)) <;> decide
  simp only [search, step, he, Bool.true_or]

end Pentagulation.LowerBridge.Disk
