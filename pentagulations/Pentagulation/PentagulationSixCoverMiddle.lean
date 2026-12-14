import Pentagulation.PentagulationSixCoverCommon

/-!
# Chordless middle pieces

An empty middle is a triangle or a quadrilateral, with every vertex on a
port. Otherwise there are two adjacent interiors and six rim vertices.
The four distinct port ends have degree three and the two other rim
vertices have degree four. These facts suffice for the degree tests when
joining pieces.
-/

namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {P : Finset D}

def ends (K : Disk V D F) (P : Finset D) := P.image K.tail ∪ P.image (K.tail ∘ K.reverse)

omit [DecidableEq D] [DecidableEq F] in
theorem mem_ends {x : V} : x ∈ ends K P ↔ ∃ d ∈ P, EndAt K d x := by
  simp only [ends, mem_union, mem_image, Function.comp_apply, EndAt, eq_comm,
    ← exists_or, ← and_or_left]

omit [DecidableEq D] [DecidableEq F] in
theorem ends_le : (ends K P).card ≤ 2 * P.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

namespace Marked

omit [DecidableEq D] in
theorem ends_subset (h : Marked K P) : ends K P ⊆ K.boundaryVertices := by
  intro x hx
  apply (K.mem_boundaryVertices _).mpr
  obtain ⟨d, hd, rfl | rfl⟩ := mem_ends.mp hx
  · exact ⟨_, rfl, h.rim _ hd⟩
  · exact ⟨K.next d, K.facial_step _, (K.face_next _).trans (h.rim _ hd)⟩

omit [DecidableEq D] in
theorem high (h : Marked K P) {x : V} (hx : x ∉ ends K P) : 4 ≤ K.degree x :=
  le_of_not_gt fun e => hx (mem_ends.mpr (h.low x (by omega)))

omit [DecidableEq D] in
theorem off_ends (h : Marked K P) (ch : Chordless K)
    {x : V} (hx : x ∈ K.boundaryVertices \ ends K P) :
    2 ≤ (nbr K x ∩ K.interiorVertices).card := by
  obtain ⟨hx, he⟩ := mem_sdiff.mp hx
  have hh := h.high he
  rw [rim_degree h.len ch ((K.mem_boundaryVertices _).mp hx)] at hh
  omega

omit [DecidableEq D] in
theorem few (h : Marked K P) (ch : Chordless K) (two : P.card = 2)
    (hj : K.interiorVertices.card ≤ 1) :
    K.interiorVertices.card = 0 ∧ (K.boundaryLength = 3 ∨ K.boundaryLength = 4) ∧
      ends K P = K.boundaryVertices ∧ ∀ x, K.degree x = 2 := by
  have he : ends K P = K.boundaryVertices := by
    refine Subset.antisymm h.ends_subset ?_
    intro x hx
    by_contra hne
    have := (h.off_ends ch (mem_sdiff.mpr ⟨hx, hne⟩)).trans (card_le_card inter_subset_right)
    omega
  have h4 := ends_le (K := K) (P := P)
  rw [he, K.card_boundaryVertices, two] at h4
  have hj₀ : K.interiorVertices = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
    have hlo := rimNbr_lower h.reg ((K.mem_interiorVertices _).mp hu)
    have hhi : (rimNbr K u).card ≤ K.boundaryVertices.card := card_le_card inter_subset_right
    rw [K.card_boundaryVertices] at hhi
    omega
  have hlen := h.len
  refine ⟨by rw [hj₀, card_empty], by omega, he, fun x => ?_⟩
  have hx : K.OnBoundary x := by
    by_contra hn
    exact notMem_empty x (hj₀ ▸ (K.mem_interiorVertices _).mpr hn)
  rw [rim_degree h.len ch hx, hj₀, inter_empty, card_empty]

omit [DecidableEq D] in
theorem pair (h : Marked K P) (ch : Chordless K) (two : P.card = 2)
    (hj : K.interiorVertices.card = 2) :
    K.boundaryLength = 6 ∧ (ends K P).card = 4 ∧
      (∀ x ∈ ends K P, K.degree x = 3) ∧
      (∀ x ∈ K.boundaryVertices \ ends K P, K.degree x = 4) ∧
      ∃ u v, u ≠ v ∧ K.interiorVertices = {u,v} ∧ v ∈ nbr K u := by
  obtain ⟨u, v, hne, he⟩ := card_eq_two.mp hj
  have hu : ¬ K.OnBoundary u := (K.mem_interiorVertices _).mp (by simp [he])
  have hv : ¬ K.OnBoundary v := (K.mem_interiorVertices _).mp (by simp [he])
  let A := rimNbr K u
  let B := rimNbr K v
  have ha : 4 ≤ A.card := by have hl := rimNbr_lower h.reg hu; rw [hj] at hl; unfold A; omega
  have hb : 4 ≤ B.card := by have hl := rimNbr_lower h.reg hv; rw [hj] at hl; unfold B; omega
  have hlow : (A ∩ B).card ≤ 2 := common_le_two hu hv hne
  have hsub : A ∪ B ⊆ K.boundaryVertices := union_subset inter_subset_right inter_subset_right
  have hother : K.boundaryVertices \ ends K P ⊆ A ∩ B := by
    intro x hx
    have ht := h.off_ends ch hx
    have eq : nbr K x ∩ K.interiorVertices = K.interiorVertices :=
      eq_of_subset_of_card_le inter_subset_right (hj ▸ ht)
    have hs : K.interiorVertices ⊆ nbr K x := eq ▸ inter_subset_left
    have hu' : u ∈ nbr K x := hs (by simp [he])
    have hv' : v ∈ nbr K x := hs (by simp [he])
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨nbr_symm.mp hu', (mem_sdiff.mp hx).1⟩,
      mem_inter.mpr ⟨nbr_symm.mp hv', (mem_sdiff.mp hx).1⟩⟩
  have hsum := card_union_add_card_inter A B
  have hhi := card_le_card hsub
  have hrest := card_le_card hother
  have hdiff := card_sdiff_add_card_eq_card h.ends_subset
  have hends := ends_le (K := K) (P := P)
  have hlen := K.card_boundaryVertices
  have hun : A ∪ B = K.boundaryVertices := eq_of_subset_of_card_le hsub (by omega)
  have hin : K.boundaryVertices \ ends K P = A ∩ B :=
    eq_of_subset_of_card_le hother (by omega)
  refine ⟨by omega, by omega, ?_, ?_, u, v, hne, he, ?_⟩
  · intro x hx
    have hxb := h.ends_subset hx
    have hab : x ∈ A ∪ B := hun.symm ▸ hxb
    have hn : x ∉ A ∩ B := by rw [← hin]; simp [hx]
    have hi : x ∈ A ↔ u ∈ nbr K x := by
      change x ∈ nbr K u ∩ K.boundaryVertices ↔ _
      rw [mem_inter, and_iff_left hxb, nbr_symm]
    have hj' : x ∈ B ↔ v ∈ nbr K x := by
      change x ∈ nbr K v ∩ K.boundaryVertices ↔ _
      rw [mem_inter, and_iff_left hxb, nbr_symm]
    rw [mem_union, hi, hj'] at hab
    rw [mem_inter, hi, hj'] at hn
    rw [rim_degree h.len ch ((K.mem_boundaryVertices _).mp hxb), he]
    rcases hab with ha' | hb'
    · have hn' : v ∉ nbr K x := fun h' => hn ⟨ha', h'⟩
      have eq : nbr K x ∩ {u,v} = {u} := by ext z; simp; grind
      rw [eq, card_singleton]
    · have hn' : u ∉ nbr K x := fun h' => hn ⟨h', hb'⟩
      have eq : nbr K x ∩ {u,v} = {v} := by ext z; simp; grind
      rw [eq, card_singleton]
  · intro x hx
    rw [rim_degree h.len ch ((K.mem_boundaryVertices _).mp (mem_sdiff.mp hx).1)]
    have ht := h.off_ends ch hx
    have hl : (nbr K x ∩ K.interiorVertices).card ≤ K.interiorVertices.card :=
      card_le_card inter_subset_right
    omega
  · by_contra hv'
    have hsub' : nbr K u ⊆ A := by
      intro x hx
      refine mem_inter.mpr ⟨hx, (K.mem_boundaryVertices _).mpr ?_⟩
      by_contra hno
      have hi := (K.mem_interiorVertices _).mpr hno
      rw [he, mem_insert, mem_singleton] at hi
      exact hi.elim (fun e => not_mem_nbr (e ▸ hx)) (fun e => hv' (e ▸ hx))
    have h5 := card_le_card hsub'
    rw [nbr_card, h.reg.1 u hu] at h5
    omega

end Marked
end Pentagulation.Six.Cover
