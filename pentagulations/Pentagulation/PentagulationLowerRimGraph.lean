import Pentagulation.PentagulationLowerRim

/-!
# The rim graph of the opened dual fan

Its vertices are primal pentagons. Its edges cross primal edges that touch
a marked vertex and have a pentagon on both sides.
-/

namespace Pentagulation.SphereMap

variable {n p v : ℕ} (M : SphereMap n p v)

/-- A vertex on the boundary of the marked face. -/
def OnMarked (x : Fin v) : Prop :=
  ∃ i : Fin n, x = M.tail (Sum.inl i)

/-- The graph of the dual fan rim, with off-rim pentagons left isolated. -/
def rimGraph (hn : 3 ≤ n) : SimpleGraph (Fin p) where
  Adj f g := ∃ d, dartFace d = some f ∧ dartFace (M.reverse d) = some g ∧
    (M.OnMarked (M.tail d) ∨ M.OnMarked (M.tail (M.reverse d)))
  symm := ⟨by
    rintro f g ⟨d, hf, hg, ht⟩
    refine ⟨M.reverse d, hg, ?_, ?_⟩
    · rwa [M.reverse_reverse]
    · rw [M.reverse_reverse]
      exact ht.symm⟩
  loopless := ⟨by
    rintro f ⟨d, hf, hg, _⟩
    exact M.dartFace_reverse_ne hn d (hg.trans hf.symm)⟩

private theorem exists_iterates_avoid {α : Type*} (rot : α → α) {marked target : α}
    (h : ∃ k, (rot^[k]) (rot marked) = target) (hne : target ≠ marked) :
    ∃ k, (rot^[k]) (rot marked) = target ∧
      ∀ j ≤ k, (rot^[j]) (rot marked) ≠ marked := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun j hj hj' => ?_⟩
  have hk := Nat.find_spec h
  have hlt : j < Nat.find h := by
    rcases hj.eq_or_lt with he | he
    · exact (hne (hk.symm.trans (he ▸ hj'))).elim
    · exact he
  have hreturn : (rot^[j + 1]) (rot marked) = rot marked := by
    rw [Function.iterate_succ_apply', hj']
  have hsum : Nat.find h - (j + 1) + (j + 1) = Nat.find h := Nat.sub_add_cancel hlt
  have hshort : (rot^[Nat.find h - (j + 1)]) (rot marked) = target := by
    calc
      _ = (rot^[Nat.find h - (j + 1)]) ((rot^[j + 1]) (rot marked)) :=
        congrArg (rot^[Nat.find h - (j + 1)]) hreturn.symm
      _ = target := by rwa [← Function.iterate_add_apply, hsum]
  have hmin := Nat.find_min' h hshort
  omega

/-- The pentagons incident with one marked vertex are joined by rim edges. -/
theorem acrossMarked_reachable_of_contact (hn : 3 ≤ n) (i : Fin n) {f : Fin p}
    {j : Fin 5} (hcontact : M.tail (Sum.inr (f, j)) = M.tail (Sum.inl i)) :
    (M.rimGraph hn).Reachable (M.acrossMarked hn i) f := by
  let m : Dart n p := Sum.inl i
  let rot := faceNext n p ∘ M.reverse
  let pos (k : ℕ) := (rot^[k]) (rot m)
  have ht (k : ℕ) : M.tail (pos k) = M.tail m := by
    induction k with
    | zero => exact M.tail_rot m
    | succ k ih =>
      simp only [pos, Function.iterate_succ_apply', rot, Function.comp_apply, M.tail_rot]
      exact ih
  obtain ⟨k, hk, havoid⟩ := exists_iterates_avoid rot
    (M.vertex_orbit (rot m) (Sum.inr (f, j)) ((M.tail_rot m).trans hcontact.symm))
    (by simp [m])
  have hfaces (l : ℕ) (hl : l ≤ k) : ∃ g, dartFace (pos l) = some g := by
    cases hd : pos l with
    | inl a =>
      have ha : a = i := M.boundary_simple ((congrArg M.tail hd).symm.trans (ht l))
      exact (havoid l hl (hd.trans (congrArg Sum.inl ha))).elim
    | inr pair => exact ⟨pair.1, rfl⟩
  have reach (l : ℕ) (hl : l ≤ k) (g : Fin p) (hg : dartFace (pos l) = some g) :
      (M.rimGraph hn).Reachable (M.acrossMarked hn i) g := by
    induction l generalizing g with
    | zero =>
      have face : dartFace (pos 0) = some (M.acrossMarked hn i) := by
        change dartFace (faceNext n p (M.reverse (Sum.inl i))) = _
        rw [dartFace_faceNext, M.dartFace_acrossMarked hn i]
      obtain rfl := Option.some.inj (hg.symm.trans face)
      exact SimpleGraph.Reachable.rfl
    | succ l ih =>
      obtain ⟨previous, hp⟩ := hfaces l (by omega)
      have hstep : dartFace (M.reverse (pos l)) = some g := by
        simpa only [pos, Function.iterate_succ_apply', rot, Function.comp_apply, dartFace_faceNext]
          using hg
      exact (ih (by omega) previous hp).trans (SimpleGraph.Adj.reachable
        ⟨pos l, hp, hstep, Or.inl ⟨i, ht l⟩⟩)
  exact reach k le_rfl f (by rw [show pos k = Sum.inr (f, j) from hk]; rfl)

/-- Every two rim pentagons are joined using only edges of the dual fan rim. -/
theorem rimGraph_reachable (hn : 3 ≤ n) {f g : Fin p}
    (hf : f ∈ M.rimPentagons) (hg : g ∈ M.rimPentagons) :
    (M.rimGraph hn).Reachable f g := by
  classical
  have contacts {h : Fin p} (hm : h ∈ M.rimPentagons) :
      ∃ i : Fin n, (M.rimGraph hn).Reachable (M.acrossMarked hn i) h := by
    have hpos : 0 < (M.rimCorners h).card := by simpa [rimPentagons] using hm
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨i, hi⟩ := M.mem_rimCorners.mp hj
    exact ⟨i, M.acrossMarked_reachable_of_contact hn i hi⟩
  have along (i : Fin n) : (M.rimGraph hn).Reachable
      (M.acrossMarked hn i) (M.acrossMarked hn (finRotate n i)) := by
    obtain ⟨j, hj⟩ := M.acrossMarked_dart hn i
    apply SimpleGraph.Reachable.symm
    apply M.acrossMarked_reachable_of_contact hn (finRotate n i) (j := j)
    rw [← hj]
    exact (M.tail_faceNext (Sum.inl i)).symm
  obtain ⟨i, hi⟩ := contacts hf
  obtain ⟨j, hj⟩ := contacts hg
  have hne (k : Fin n) : finRotate n k ≠ k := by
    simpa [Equiv.Perm.mem_support] using
      (show k ∈ (finRotate n).support by rw [support_finRotate_of_le (by omega)]; simp)
  obtain ⟨l, hl⟩ := (isCycle_finRotate_of_le (by omega)).exists_pow_eq (hne i) (hne j)
  have hreach (k : ℕ) : (M.rimGraph hn).Reachable
      (M.acrossMarked hn i) (M.acrossMarked hn (((finRotate n) ^ k) i)) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (along _)
  exact hi.symm.trans ((hl ▸ hreach l).trans hj)

/-- An edge whose endpoints both lie on the marked boundary is a marked edge. -/
theorem dartFace_eq_none_of_marked_endpoints (hc : ThreeConnected M.graph) (hn : 0 < n)
    {d : Dart n p} (ht : M.OnMarked (M.tail d)) (hh : M.OnMarked (M.tail (M.reverse d))) :
    dartFace d = none ∨ dartFace (M.reverse d) = none := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hh
  rcases (M.boundary_adj_iff hc hn i j).mp ⟨d, hi, hj⟩ with h | h
  · have he : d = Sum.inl i := M.unique_dart (Prod.ext hi (hj.trans (by
      change M.tail (Sum.inl j) = M.tail (M.reverse (Sum.inl i))
      rw [← M.tail_faceNext (Sum.inl i)]
      exact congrArg (fun k => M.tail (Sum.inl k)) h.symm)))
    exact Or.inl (he ▸ rfl)
  · have he : M.reverse d = Sum.inl j := M.unique_dart (Prod.ext hj (by
      change M.tail (M.reverse (M.reverse d)) = M.tail (M.reverse (Sum.inl j))
      rw [M.reverse_reverse, ← M.tail_faceNext (Sum.inl j), hi]
      exact congrArg (fun k => M.tail (Sum.inl k)) h.symm))
    exact Or.inr (he ▸ rfl)

/-- The two pentagon edges that cross between marked and unmarked vertices
become the two rim edges at the corresponding dual vertex. -/
noncomputable def rimTransitions (f : Fin p) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun j =>
    (j ∈ M.rimCorners f ∧ finRotate 5 j ∉ M.rimCorners f) ∨
    (j ∉ M.rimCorners f ∧ finRotate 5 j ∈ M.rimCorners f))

private theorem card_transitions_of_consecutive :
    ∀ s : Finset (Fin 5), 0 < s.card → s.card ≤ 2 →
      (∀ i j : Fin 5, i ∈ s → j ∈ s → i ≠ j → finRotate 5 i = j ∨ finRotate 5 j = i) →
      (Finset.univ.filter (fun j : Fin 5 =>
        (j ∈ s ∧ finRotate 5 j ∉ s) ∨ (j ∉ s ∧ finRotate 5 j ∈ s))).card = 2 := by
  decide

theorem card_rimTransitions (hc : ThreeConnected M.graph) (hn : 0 < n)
    {f : Fin p} (hf : f ∈ M.rimPentagons) : (M.rimTransitions f).card = 2 := by
  classical
  apply card_transitions_of_consecutive (M.rimCorners f)
  · simpa [rimPentagons] using hf
  · exact M.card_rimCorners_le_two hc hn f
  · intro i j hi hj hij
    obtain ⟨a, ha⟩ := M.mem_rimCorners.mp hi
    obtain ⟨b, hb⟩ := M.mem_rimCorners.mp hj
    exact (M.boundary_contact hc hn hij ha hb).1.imp
      (fun h => congrArg Prod.snd (Sum.inr.inj h)) (fun h => congrArg Prod.snd (Sum.inr.inj h))

private theorem mem_rimTransitions_iff {f : Fin p} {j : Fin 5} :
    j ∈ M.rimTransitions f ↔
      (M.OnMarked (M.tail (Sum.inr (f, j))) ∧
        ¬M.OnMarked (M.tail (M.reverse (Sum.inr (f, j))))) ∨
      (¬M.OnMarked (M.tail (Sum.inr (f, j))) ∧
        M.OnMarked (M.tail (M.reverse (Sum.inr (f, j))))) := by
  classical
  have hnext : M.tail (Sum.inr (f, finRotate 5 j)) = M.tail (M.reverse (Sum.inr (f, j))) :=
    M.tail_faceNext (Sum.inr (f, j))
  simp only [rimTransitions, Finset.mem_filter, Finset.mem_univ, true_and, mem_rimCorners, OnMarked, hnext]

private theorem exists_neighbor_at_transition (hn : 3 ≤ n) {f : Fin p} {j : Fin 5}
    (hj : j ∈ M.rimTransitions f) :
    ∃ g, dartFace (M.reverse (Sum.inr (f, j))) = some g ∧ (M.rimGraph hn).Adj f g := by
  let d : Dart n p := Sum.inr (f, j)
  have hcross := M.mem_rimTransitions_iff.mp hj
  cases hrev : M.reverse d with
  | inl i =>
    have ht : M.OnMarked (M.tail d) :=
      ⟨finRotate n i, (M.tail_rot d).symm.trans (congrArg (fun e => M.tail (faceNext n p e)) hrev)⟩
    have hh : M.OnMarked (M.tail (M.reverse d)) := ⟨i, congrArg M.tail hrev⟩
    rcases hcross with h | h
    · exact (h.2 hh).elim
    · exact (h.1 ht).elim
  | inr pair =>
    have hg : dartFace (M.reverse d) = some pair.1 := by rw [hrev]; rfl
    exact ⟨pair.1, rfl, d, rfl, hg, hcross.imp And.left And.right⟩

/-- Each vertex of the dual fan rim has degree two within the rim graph. -/
theorem rimGraph_degree (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    [DecidableRel (M.rimGraph hn).Adj] {f : Fin p} (hf : f ∈ M.rimPentagons) :
    (M.rimGraph hn).degree f = 2 := by
  classical
  let A := M.rimTransitions f
  let G := M.rimGraph hn
  have existsNeighbor (j : ↥A) :=
    M.exists_neighbor_at_transition hn j.property
  let neighbor (j : ↥A) : G.neighborSet f :=
    ⟨(existsNeighbor j).choose, (existsNeighbor j).choose_spec.2⟩
  have hface (j : ↥A) :
      dartFace (M.reverse (Sum.inr (f, j.val))) = some (neighbor j).val :=
    (existsNeighbor j).choose_spec.1
  have hinj : Function.Injective neighbor := by
    intro i j he
    apply Subtype.ext
    have hrev := (hface i).trans ((congrArg (fun g : G.neighborSet f => some g.val) he).trans
      (hface j).symm)
    have hd : (Sum.inr (f, i.val) : Dart n p) = Sum.inr (f, j.val) :=
      M.dual_dart_injective hc hn (Prod.ext rfl hrev)
    exact congrArg Prod.snd (Sum.inr.inj hd)
  have hsurj : Function.Surjective neighbor := by
    rintro ⟨g, d, hf, hg, hm⟩
    cases d with
    | inl i => simp [dartFace] at hf
    | inr pair =>
      obtain ⟨f', j⟩ := pair
      have he : f' = f := by simpa [dartFace] using hf
      subst f'
      have hj : j ∈ A := by
        apply M.mem_rimTransitions_iff.mpr
        have hnot : ¬(M.OnMarked (M.tail (Sum.inr (f, j))) ∧
            M.OnMarked (M.tail (M.reverse (Sum.inr (f, j))))) := by
          rintro ⟨ht, hh⟩
          rcases M.dartFace_eq_none_of_marked_endpoints hc (by omega) ht hh with h | h
          · simp [dartFace] at h
          · rw [hg] at h
            cases h
        rcases hm with ht | hh
        · exact Or.inl ⟨ht, fun hh => hnot ⟨ht, hh⟩⟩
        · exact Or.inr ⟨fun ht => hnot ⟨ht, hh⟩, hh⟩
      exact ⟨⟨j, hj⟩, Subtype.ext (Option.some.inj ((hface ⟨j, hj⟩).symm.trans hg))⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective neighbor ⟨hinj, hsurj⟩)
  rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at hcard
  exact hcard.symm.trans (M.card_rimTransitions hc (by omega) hf)

/-- The endpoints of each rim edge are rim pentagons. -/
theorem rimGraph_adj_mem (hn : 3 ≤ n) {f g : Fin p} (h : (M.rimGraph hn).Adj f g) :
    f ∈ M.rimPentagons := by
  obtain ⟨d, hf, _, ht⟩ := h
  rcases d with i | ⟨f', j⟩
  · simp [dartFace] at hf
  have he : f' = f := by simpa [dartFace] using hf
  subst f'
  have positive : 0 < (M.rimCorners f).card := by
    apply Finset.card_pos.mpr
    rcases ht with ht | hh
    · exact ⟨j, M.mem_rimCorners.mpr ht⟩
    · obtain ⟨i, hi⟩ := hh
      exact ⟨finRotate 5 j, M.mem_rimCorners.mpr
        ⟨i, (M.tail_faceNext (Sum.inr (f, j))).trans hi⟩⟩
  simpa [rimPentagons] using positive

/-- The rim graph restricted to the pentagons that meet the marked face. -/
noncomputable def openedRim (hn : 3 ≤ n) : SimpleGraph ↥M.rimPentagons :=
  (M.rimGraph hn).induce {f | f ∈ M.rimPentagons}

theorem openedRim_connected (hc : ThreeConnected M.graph) (hn : 3 ≤ n) :
    (M.openedRim hn).Connected := by
  have hp : 0 < M.rimPentagons.card := by rw [M.card_rimPentagons hc hn]; omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hp
  have : Nonempty ↥M.rimPentagons := ⟨⟨f, hf⟩⟩
  refine ⟨fun a b => ?_⟩
  have lift {f g} (walk : (M.rimGraph hn).Walk f g) :
      ∀ hf : f ∈ M.rimPentagons, ∀ hg : g ∈ M.rimPentagons,
        (M.openedRim hn).Reachable ⟨f, hf⟩ ⟨g, hg⟩ := by
    induction walk with
    | nil => exact fun _ _ => SimpleGraph.Reachable.rfl
    | @cons f u g edge _ ih =>
      intro hf hg
      have hu := M.rimGraph_adj_mem hn edge.symm
      exact (SimpleGraph.Adj.reachable (G := M.openedRim hn) (u := ⟨f, hf⟩) (v := ⟨u, hu⟩) edge).trans
        (ih hu hg)
  obtain ⟨walk⟩ := M.rimGraph_reachable hn a.property b.property
  exact lift walk a.property b.property

theorem openedRim_degree (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    [DecidableRel (M.openedRim hn).Adj] (f : ↥M.rimPentagons) :
    (M.openedRim hn).degree f = 2 := by
  classical
  have hs : (M.rimGraph hn).neighborSet f.val ⊆ {g | g ∈ M.rimPentagons} :=
    fun _ h => M.rimGraph_adj_mem hn ((show (M.rimGraph hn).Adj f.val _ from h).symm)
  let e : (M.openedRim hn).neighborSet f ≃ (M.rimGraph hn).neighborSet f.val :=
    { toFun := fun g => ⟨g.val.val, g.property⟩
      invFun := fun g => ⟨⟨g.val, hs g.property⟩, g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Fintype.card_congr e
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hcard
  exact hcard.trans (M.rimGraph_degree hc hn f.property)

end Pentagulation.SphereMap
