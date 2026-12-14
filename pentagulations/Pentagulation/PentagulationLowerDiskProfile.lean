import Pentagulation.PentagulationLowerDisk

/-!
# Boundary words and the count of inward edges
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] (K : Disk V D F)

noncomputable def boundaryIndex (d₀ : D) (h₀ : K.face d₀ = none) :
    Fin K.boundaryLength ≃ ↥K.boundaryVertices :=
  (K.boundaryDarts d₀ h₀).trans (Equiv.ofBijective
    (fun d => ⟨K.tail d.val, Finset.mem_image_of_mem _ d.property⟩) ⟨
      fun d e h => Subtype.ext (K.tail_injective_on_face none d.property e.property (congrArg Subtype.val h)),
      fun ⟨_, hv⟩ => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨⟨d, hd⟩, rfl⟩⟩)

theorem boundaryIndex_val (d₀ : D) (h₀ : K.face d₀ = none) (i : Fin K.boundaryLength) :
    (K.boundaryIndex d₀ h₀ i).val = K.tail ((K.next^[i.val]) d₀) :=
  congrArg K.tail (K.boundaryDarts_apply d₀ h₀ i)

theorem boundaryWord_ofFn (tag : V → Bool) (d₀ : D) (h₀ : K.face d₀ = none) :
    K.boundaryWord tag d₀ = List.ofFn (fun i : Fin K.boundaryLength =>
      2 * K.degree (K.boundaryIndex d₀ h₀ i).val + if tag (K.boundaryIndex d₀ h₀ i).val then 1 else 0) := by
  apply List.ext_getElem
  · simp [boundaryWord]
  · intro i hi hj
    simp only [boundaryWord, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      K.boundaryIndex_val]

theorem sum_word_map_degree (tag : V → Bool) (d₀ : D) (h₀ : K.face d₀ = none) (g : ℕ → ℕ) :
    ((K.boundaryWord tag d₀).map (fun x => g (x / 2))).sum =
      ∑ v ∈ K.boundaryVertices, g (K.degree v) := by
  rw [K.boundaryWord_ofFn tag d₀ h₀, List.map_ofFn, List.sum_ofFn]
  conv_rhs => rw [← Finset.sum_coe_sort]
  have h (i : Fin K.boundaryLength) :
      (2 * K.degree (K.boundaryIndex d₀ h₀ i).val +
        if tag (K.boundaryIndex d₀ h₀ i).val then 1 else 0) / 2 =
      K.degree (K.boundaryIndex d₀ h₀ i).val := by split_ifs <;> omega
  simp only [Function.comp_apply, h]
  exact Equiv.sum_comp (K.boundaryIndex d₀ h₀) (fun v => g (K.degree v.val))

theorem inside_profile (tag : V → Bool) (d₀ : D) (h₀ : K.face d₀ = none) (h : K.Regular) :
    (⟨K.boundaryWord tag d₀, K.surplus⟩ : LowerProfiles.Profile).inside = K.interiorVertices.card := by
  unfold LowerProfiles.Profile.inside LowerProfiles.Profile.verticesBeforeSubtraction
  have hs := K.euler_interior_add_four_mul_boundary h
  have hsum := K.sum_word_map_degree tag d₀ h₀ id
  simp only [id_eq] at hsum
  change 6 + 2 * K.surplus + ((K.boundaryWord tag d₀).map (· / 2)).sum -
    (4 * (K.boundaryWord tag d₀).length) = K.interiorVertices.card
  rw [hsum, ← hs]
  simp [boundaryWord]

/-- With no interior edges joining two boundary vertices, the boundary degrees
count two outer edges per boundary vertex and at most five inward edges per
interior vertex. -/
theorem sum_boundary_degree_le (h : K.Regular)
    (hTag : K.TagSafe (fun v => decide (K.OnBoundary v))) :
    (∑ v ∈ K.boundaryVertices, K.degree v) ≤
      2 * K.boundaryLength + 5 * K.interiorVertices.card := by
  classical
  let out := K.faceDarts none
  let B := (Finset.univ : Finset D).filter fun d => K.tail d ∈ K.boundaryVertices
  let C := (Finset.univ : Finset D).filter fun d => K.tail (K.reverse d) ∈ K.interiorVertices
  have hsub : B ⊆ out ∪ out.map K.reverse.toEmbedding ∪ C := by
    intro d hd
    have ht := (K.mem_boundaryVertices _).mp (Finset.mem_filter.mp hd).2
    by_cases hh : K.OnBoundary (K.tail (K.reverse d))
    · rcases hTag d (decide_eq_true ht) (decide_eq_true hh) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((K.mem_faceDarts ..).mpr h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨K.reverse d, (K.mem_faceDarts ..).mpr h, K.reverse_involutive d⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (K.mem_interiorVertices _).mpr hh⟩)
  have hc : C.card = 5 * K.interiorVertices.card := by
    have he : C.card = ((Finset.univ : Finset D).filter fun d => K.tail d ∈ K.interiorVertices).card := by
      refine Finset.card_bij' (fun d _ => K.reverse d) (fun d _ => K.reverse d) ?_ ?_
        (fun d _ => K.reverse_involutive d) (fun d _ => K.reverse_involutive d)
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [K.reverse_involutive]; exact (Finset.mem_filter.mp hd).2⟩
    rw [he, ← Finset.sum_card_fiberwise_eq_card_filter]
    change ∑ v ∈ K.interiorVertices, K.degree v = _
    rw [Finset.sum_const_nat (fun v hv => h.1 v ((K.mem_interiorVertices v).mp hv)), mul_comm]
  have hb : ∑ v ∈ K.boundaryVertices, K.degree v = B.card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ _ _
  rw [hb]
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' := Finset.card_union_le out (out.map K.reverse.toEmbedding)
  rw [Finset.card_map] at h'
  change _ ≤ K.boundaryLength + K.boundaryLength at h'
  rw [hc] at hu
  omega

end Pentagulation.LowerBridge.Disk
