import Pentagulation.PentagulationLowerRimGraph

/-!
# The graph left after opening the dual fan

The degree-four vertices are precisely the pentagons across the marked
edges. Every other vertex keeps its five incident edges.
-/

namespace Pentagulation.SphereMap

variable {n p v : ℕ} (M : SphereMap n p v)

/-- The graph obtained by deleting the marked dual vertex. -/
def openedGraph (hn : 3 ≤ n) : SimpleGraph (Fin p) where
  Adj f g := ∃ d, dartFace d = some f ∧ dartFace (M.reverse d) = some g
  symm := ⟨by
    rintro f g ⟨d, hf, hg⟩
    exact ⟨M.reverse d, hg, by rwa [M.reverse_reverse]⟩⟩
  loopless := ⟨by
    rintro f ⟨d, hf, hg⟩
    exact M.dartFace_reverse_ne hn d (hg.trans hf.symm)⟩

theorem rimGraph_le_openedGraph (hn : 3 ≤ n) : M.rimGraph hn ≤ M.openedGraph hn :=
  fun _ _ ⟨d, hf, hg, _⟩ => ⟨d, hf, hg⟩

/-- The positions of a pentagon that are deleted when the fan is opened. -/
noncomputable def deletedPositions (f : Fin p) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun j => dartFace (M.reverse (Sum.inr (f, j))) = none)

private theorem reverse_of_deleted {f : Fin p} {j : Fin 5} (h : j ∈ M.deletedPositions f) :
    ∃ i : Fin n, M.reverse (Sum.inr (f, j)) = Sum.inl i := by
  have hf : dartFace (M.reverse (Sum.inr (f, j))) = none := by simpa [deletedPositions] using h
  cases hd : M.reverse (Sum.inr (f, j)) with
  | inl i => exact ⟨i, rfl⟩
  | inr pair => simp [hd, dartFace] at hf

private theorem acrossMarked_eq_of_reverse (hn : 3 ≤ n) {f : Fin p} {j : Fin 5} {i : Fin n}
    (h : M.reverse (Sum.inr (f, j)) = Sum.inl i) : M.acrossMarked hn i = f := by
  have he : M.reverse (Sum.inl i) = Sum.inr (f, j) := by rw [← h, M.reverse_reverse]
  exact Option.some.inj ((M.dartFace_acrossMarked hn i).symm.trans (congrArg dartFace he))

/-- A pentagon loses one dart if it shares a marked edge and zero otherwise. -/
theorem card_deletedPositions (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (f : Fin p) :
    (M.deletedPositions f).card = if (M.rimCorners f).card = 2 then 1 else 0 := by
  classical
  by_cases h : (M.rimCorners f).card = 2
  · obtain ⟨i, hi⟩ := (M.exists_acrossMarked_iff hc hn f).mpr h
    obtain ⟨j, hj⟩ := M.acrossMarked_dart hn i
    have hj' : M.reverse (Sum.inr (f, j)) = Sum.inl i := by rw [← hi, ← hj, M.reverse_reverse]
    have he : M.deletedPositions f = {j} := by
      ext k
      constructor
      · intro hk
        obtain ⟨l, hl⟩ := M.reverse_of_deleted hk
        have hil : i = l := M.acrossMarked_injective hc hn
          (hi.trans (M.acrossMarked_eq_of_reverse hn hl).symm)
        have hk' : (Sum.inr (f, k) : Dart n p) = Sum.inr (f, j) :=
          M.reverse.injective (hl.trans ((congrArg Sum.inl hil).symm.trans hj'.symm))
        change k ∈ ({j} : Finset (Fin 5))
        rw [Finset.mem_singleton]
        exact congrArg Prod.snd (Sum.inr.inj hk')
      · intro hk
        obtain rfl := Finset.mem_singleton.mp hk
        simp only [deletedPositions, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hj']
        rfl
    simp [h, he]
  · have he : M.deletedPositions f = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨i, hi⟩ := M.reverse_of_deleted hj
      exact h ((M.exists_acrossMarked_iff hc hn f).mp ⟨i, M.acrossMarked_eq_of_reverse hn hi⟩)
    simp [h, he]

/-- The opened dual graph has degree four at a pentagon sharing a marked
edge, and degree five at every other pentagon. -/
theorem openedGraph_degree (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    [DecidableRel (M.openedGraph hn).Adj] (f : Fin p) :
    (M.openedGraph hn).degree f = if (M.rimCorners f).card = 2 then 4 else 5 := by
  classical
  let A := (M.deletedPositions f)ᶜ
  have hasFace (j : ↥A) : ∃ g, dartFace (M.reverse (Sum.inr (f, j.val))) = some g := by
    have h : j.val ∉ M.deletedPositions f := Finset.mem_compl.mp j.property
    have hn' : dartFace (M.reverse (Sum.inr (f, j.val))) ≠ none := by
      simpa [deletedPositions] using h
    exact Option.ne_none_iff_exists'.mp hn'
  let neighbor (j : ↥A) : (M.openedGraph hn).neighborSet f :=
    ⟨(hasFace j).choose, ⟨Sum.inr (f, j.val), rfl, (hasFace j).choose_spec⟩⟩
  have hneighbor (j : ↥A) :
      dartFace (M.reverse (Sum.inr (f, j.val))) = some (neighbor j).val := (hasFace j).choose_spec
  have hinj : Function.Injective neighbor := by
    intro i j he
    apply Subtype.ext
    have hrev := (hneighbor i).trans
      ((congrArg (fun g : (M.openedGraph hn).neighborSet f => some g.val) he).trans (hneighbor j).symm)
    have hd : (Sum.inr (f, i.val) : Dart n p) = Sum.inr (f, j.val) :=
      M.dual_dart_injective hc hn (Prod.ext rfl hrev)
    exact congrArg Prod.snd (Sum.inr.inj hd)
  have hsurj : Function.Surjective neighbor := by
    rintro ⟨g, d, hf, hg⟩
    rcases d with i | ⟨f', j⟩
    · simp [dartFace] at hf
    · have he : f' = f := by simpa [dartFace] using hf
      subst f'
      have hj : j ∈ A := by simp [A, deletedPositions, hg]
      exact ⟨⟨j, hj⟩, Subtype.ext (Option.some.inj ((hneighbor ⟨j, hj⟩).symm.trans hg))⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective neighbor ⟨hinj, hsurj⟩)
  rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at hcard
  rw [show A.card = 5 - (M.deletedPositions f).card by simp [A, Finset.card_compl],
    M.card_deletedPositions hc hn] at hcard
  split_ifs at hcard ⊢ <;> omega

/-- Every opened-graph edge between rim pentagons lies on the rim. -/
def RimChordless (hn : 3 ≤ n) : Prop :=
  ∀ {f g : Fin p}, f ∈ M.rimPentagons → g ∈ M.rimPentagons →
    (M.openedGraph hn).Adj f g → (M.rimGraph hn).Adj f g

private theorem sum_cross_neighbors {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S T : Finset α) :
    (∑ u ∈ S, (G.neighborFinset u ∩ T).card) =
      ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  have row (u : α) (T : Finset α) :
      (G.neighborFinset u ∩ T).card = ∑ v ∈ T, if G.Adj u v then (1 : ℕ) else 0 := by
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [and_comm]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [G.adj_comm]

/-- Counting edges from the rim to the interior gives a finite range for a
potential chordless counterexample. -/
theorem le_thirty_of_rimChordless (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (hp : p < n + 14) (hfree : M.RimChordless hn) : n ≤ 30 := by
  classical
  let G := M.openedGraph hn
  let S := M.rimPentagons
  have hpartition (f : Fin p) :
      (G.neighborFinset f ∩ S).card + (G.neighborFinset f ∩ Sᶜ).card = G.degree f := by
    rw [← G.card_neighborFinset_eq_degree]
    have h := Finset.card_filter_add_card_filter_not (s := G.neighborFinset f) (p := fun g => g ∈ S)
    simpa only [Finset.filter_mem_eq_inter, ← Finset.mem_compl, Finset.filter_mem_eq_inter] using h
  have hmin (f : Fin p) (hf : f ∈ S) : 2 ≤ (G.neighborFinset f ∩ Sᶜ).card := by
    have he : G.neighborFinset f ∩ S = (M.rimGraph hn).neighborFinset f := by
      ext g
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hadj, hg⟩ => hfree hf hg hadj, fun h =>
        ⟨M.rimGraph_le_openedGraph hn h, M.rimGraph_adj_mem hn h.symm⟩⟩
    have hparts := hpartition f
    rw [he, SimpleGraph.card_neighborFinset_eq_degree, M.rimGraph_degree hc hn hf] at hparts
    have hdeg : 4 ≤ G.degree f := by
      rw [M.openedGraph_degree hc hn f]
      split_ifs <;> decide
    omega
  have hmax (f : Fin p) : (G.neighborFinset f ∩ S).card ≤ 5 := by
    calc
      _ ≤ (G.neighborFinset f).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ _ := by
        rw [G.card_neighborFinset_eq_degree, M.openedGraph_degree hc hn f]
        split_ifs <;> decide
  have hl : 2 * S.card ≤ ∑ f ∈ S, (G.neighborFinset f ∩ Sᶜ).card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (fun f hf => hmin f hf))
  have hr : (∑ f ∈ Sᶜ, (G.neighborFinset f ∩ S).card) ≤ 5 * Sᶜ.card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (fun f _ => hmax f) (s := Sᶜ))
  have hcross := sum_cross_neighbors G S Sᶜ
  have hn' : n ≤ S.card := by
    change n ≤ M.rimPentagons.card
    rw [M.card_rimPentagons hc hn]
    omega
  have hsmall : Sᶜ.card ≤ 12 := M.card_off_rim_le_twelve hc hn hp
  omega

end Pentagulation.SphereMap
