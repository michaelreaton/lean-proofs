import UnilluminableRooms.UnilluminableRoomsBridgeRays

/-! Local directions and connectedness of a simple polygon with real vertices. -/

namespace UnilluminableRooms

open Set Relation NormedSpace

theorem fin_add_one_ne {n : ℕ} (i : Fin (n+3)) : i+1 ≠ i := by
  intro h
  have h' : (1 : Fin (n+3)) = 0 := add_left_cancel (show i+1=i+0 by simpa using h)
  exact (ne_of_beq_false rfl : (1 : Fin (n+3)) ≠ 0) h'

theorem fin_sub_one_ne {n : ℕ} (i : Fin (n+3)) : i-1 ≠ i := by
  intro h
  exact fin_add_one_ne i ((sub_eq_iff_eq_add.mp h).symm)

theorem fin_prev_ne_next {n : ℕ} (i : Fin (n+3)) : i-1 ≠ i+1 := by
  simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
  exact ne_of_beq_false rfl

theorem polygon_of_bdry_cycle {R : Finset Tile} (hc : BoundaryIsSimpleCycle R) :
    IsSimpleClosedPolygon (frontier (region R)) := by
  obtain ⟨n,v,hinj,hbd⟩ := hc
  let H : IsBdryCycle R v := ⟨hinj,hbd⟩
  refine ⟨n,toR ∘ v,toR_inj'.comp hinj,?_,?_⟩
  · ext x
    simp only [mem_iUnion, Function.comp_apply]
    constructor
    · intro hx
      obtain ⟨p,q,hb,hx⟩ := frontier_covered_by_edges hx
      obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (hbd p q).1 hb
      · exact ⟨i,hx⟩
      · exact ⟨i,by rwa [segment_symm] at hx⟩
    · rintro ⟨i,hi⟩
      exact bdry_segment_subset_frontier (H.bdry_succ i) hi
  · intro i k hik x hx
    simp only [Function.comp_apply] at hx ⊢
    have hn : ¬ ((v i = v k ∧ v (i+1) = v (k+1)) ∨
        (v i = v (k+1) ∧ v (i+1) = v k)) := by
      rintro (⟨h,_⟩ | ⟨h,h'⟩)
      · exact hik (hinj h)
      · have hk := hinj h'
        subst k
        have hi := hinj h
        exact fin_prev_ne_next (i+1) (by simpa using hi)
    have HH := step_inter_subset_endpoints (H.isStep i) (H.isStep k) hn hx
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at HH ⊢
    obtain ⟨hp | hp,hq | hq⟩ := HH
    · exact False.elim (hik (hinj (toR_inj' (hp.symm.trans hq))))
    · exact ⟨Or.inr hq,Or.inl hp⟩
    · exact ⟨Or.inl hp,Or.inr hq⟩
    · exact False.elim (hik (add_right_cancel (hinj (toR_inj' (hp.symm.trans hq)))))

theorem simplePolygon_preconnected {S : Set Plane} (h : IsSimpleClosedPolygon S) :
    IsPreconnected S := by
  obtain ⟨n,w,_,rfl,_⟩ := h
  apply IsPreconnected.iUnion_of_reflTransGen
    (fun i => (convex_segment (𝕜 := ℝ) (w i) (w (i+1))).isPreconnected)
  intro i j
  let G := SimpleGraph.cycleGraph (n+3)
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have hreach := (G.reachable_iff_reflTransGen i j).1 (hconn.preconnected i j)
  refine ReflTransGen.mono (r := G.Adj) ?_ i j hreach
  intro a b hab
  have h' : a-b=1 ∨ b-a=1 := SimpleGraph.cycleGraph_adj.1 hab
  rcases h' with h' | h'
  · have e : b+1=a := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h').symm
    exact ⟨w a,left_mem_segment ℝ _ _,by rw [← e]; exact right_mem_segment ℝ _ _⟩
  · have e : a+1=b := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h').symm
    exact ⟨w b,by rw [← e]; exact right_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩

private theorem polygon_vertex_incidence {n : ℕ} {w : Fin (n+3) → Plane}
    (hinj : Function.Injective w)
    (hmeet : ∀ i k, i ≠ k →
      segment ℝ (w i) (w (i+1)) ∩ segment ℝ (w k) (w (k+1)) ⊆
        ({w (i+1),w (k+1)} : Set Plane) ∩ {w i,w k})
    (k i : Fin (n+3)) :
    w k ∈ segment ℝ (w i) (w (i+1)) ↔ i = k ∨ i = k-1 := by
  constructor
  · intro hi
    by_cases hk : i=k
    · exact Or.inl hk
    · have h := hmeet i k hk ⟨hi,left_mem_segment ℝ _ _⟩
      have h' : w k=w (i+1) ∨ w k=w (k+1) := h.1
      rcases h' with h' | h'
      · exact Or.inr (eq_sub_iff_add_eq.mpr (hinj h').symm)
      · exact False.elim (fin_add_one_ne k (hinj h').symm)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · simpa using (right_mem_segment ℝ (w (k-1)) (w k))

private theorem polygon_vertex_directions_ne {n : ℕ} {w : Fin (n+3) → Plane}
    (hinj : Function.Injective w)
    (hmeet : ∀ i k, i ≠ k →
      segment ℝ (w i) (w (i+1)) ∩ segment ℝ (w k) (w (k+1)) ⊆
        ({w (i+1),w (k+1)} : Set Plane) ∩ {w i,w k}) (k : Fin (n+3)) :
    normalize (w (k-1)-w k) ≠ normalize (w (k+1)-w k) := by
  intro h
  have h1 : w (k-1) ≠ w k := fun h => fin_sub_one_ne k (hinj h)
  have h2 : w (k+1) ≠ w k := fun h => fin_add_one_ne k (hinj h)
  have h3 : w (k-1) ≠ w (k+1) := fun h => fin_prev_ne_next k (hinj h)
  rcases le_total ‖w (k-1)-w k‖ ‖w (k+1)-w k‖ with hle | hle
  · have hA := mem_segment_of_same_direction h2 h hle
    have hB : w (k-1) ∈ segment ℝ (w (k-1)) (w ((k-1)+1)) := left_mem_segment ℝ _ _
    have HH := (hmeet (k-1) k (fin_sub_one_ne k)) ⟨hB,hA⟩
    have H : w (k-1) ∈ ({w k,w (k+1)} : Set Plane) := by simpa using HH.1
    exact (show w (k-1) = w k ∨ w (k-1) = w (k+1) from H).elim h1 h3
  · have hA := mem_segment_of_same_direction h1 h.symm hle
    rw [segment_symm] at hA
    have hB : w (k+1) ∈ segment ℝ (w k) (w (k+1)) := right_mem_segment ℝ _ _
    have hA' : w (k+1) ∈ segment ℝ (w (k-1)) (w ((k-1)+1)) := by simpa using hA
    have HH := (hmeet (k-1) k (fin_sub_one_ne k)) ⟨hA',hB⟩
    have H : w (k+1) ∈ ({w (k-1),w k} : Set Plane) := HH.2
    exact (show w (k+1) = w (k-1) ∨ w (k+1) = w k from H).elim h3.symm h2

/-- A simple polygon has exactly two local unit directions at every boundary point. -/
theorem simplePolygon_two_directions {S : Set Plane} (h : IsSimpleClosedPolygon S)
    {x : Plane} (hx : x ∈ S) :
    ∃ a b : Plane, a ≠ b ∧ localDirections S x = {a,b} := by
  obtain ⟨n,w,hinj,hS,hmeet⟩ := h
  have hU : S = ⋃ i ∈ (Finset.univ : Finset (Fin (n+3))), segment ℝ (w i) (w (i+1)) := by
    simpa using hS
  rw [hU,localDirections_segment_union]
  by_cases hV : x ∈ range w
  · obtain ⟨k,rfl⟩ := hV
    refine ⟨normalize (w (k-1)-w k),normalize (w (k+1)-w k),
      polygon_vertex_directions_ne hinj hmeet k,?_⟩
    have h1 : w (k-1) ≠ w k := fun h => fin_sub_one_ne k (hinj h)
    have h2 : w (k+1) ≠ w k := fun h => fin_add_one_ne k (hinj h)
    ext d
    simp only [mem_ofPred_eq, Finset.mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
    simp only [polygon_vertex_incidence hinj hmeet k]
    constructor
    · rintro ⟨i, (rfl | rfl), hd⟩
      · rcases hd with ⟨hne,_⟩ | ⟨_,hdir⟩
        · exact False.elim (hne rfl)
        · exact Or.inr hdir
      · simp only [sub_add_cancel] at hd
        rcases hd with ⟨_,hdir⟩ | ⟨hne,_⟩
        · exact Or.inl hdir
        · exact False.elim (hne rfl)
    · rintro (rfl | rfl)
      · exact ⟨k-1,Or.inr rfl,Or.inl ⟨h1,rfl⟩⟩
      · exact ⟨k,Or.inl rfl,Or.inr ⟨h2,rfl⟩⟩
  · rw [hS] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    have huniq : ∀ j, x ∈ segment ℝ (w j) (w (j+1)) ↔ j=i := by
      intro j
      constructor
      · intro hj
        by_contra hji
        have H := hmeet j i hji ⟨hj,hi⟩
        have H' : x = w j ∨ x = w i := H.2
        exact hV (H'.elim (fun e => ⟨j,e.symm⟩) (fun e => ⟨i,e.symm⟩))
      · rintro rfl
        exact hi
    have h1 : w i ≠ x := fun h => hV ⟨i,h⟩
    have h2 : w (i+1) ≠ x := fun h => hV ⟨i+1,h⟩
    have hne : w i ≠ w (i+1) := fun h => fin_add_one_ne i (hinj h).symm
    have hop := mem_openSegment_of_ne_left_right h1 h2 hi
    have hOpp := (interior_segment_opposite hop hne).2.2
    have hDir : normalize (w i-x) ≠ normalize (w (i+1)-x) := by
      intro h
      have hn : ‖normalize (w (i+1)-x)‖ = 1 := norm_normalize (sub_ne_zero.mpr h2)
      have he : normalize (w (i+1)-x) = 0 := by
        have hh := h.symm.trans hOpp
        let d := normalize (w (i+1)-x)
        have hh' : (2 : ℝ) • d = 0 := by
          rw [two_smul]
          exact (congrArg (fun z => z+d) hh).trans (neg_add_cancel d)
        exact (smul_eq_zero.mp hh').resolve_left (by norm_num)
      simp [he] at hn
    refine ⟨normalize (w i-x),normalize (w (i+1)-x),hDir,?_⟩
    ext d
    simp [huniq, h1, h2]

end UnilluminableRooms
