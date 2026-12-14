import Pentagulation.PentagulationLowerPeelingWitEncoding
import Pentagulation.PentagulationLowerPeelingPlanarStatement

/-!
# Necessary conditions in the profile viability test
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

theorem degree_lt_card (v : V) : K.degree v < Fintype.card V := by
  classical
  have hle : (K.dartsAt v).card ≤ (Finset.univ.erase v).card := by
    apply Finset.card_le_card_of_injOn (fun d => K.tail (K.reverse d))
    · intro d hd
      exact Finset.mem_erase.mpr ⟨(K.endpoints_ne d).symm ∘
        ((K.mem_dartsAt ..).mp hd ▸ ·), Finset.mem_univ _⟩
    · intro d hd e he heq
      exact K.unique_dart (Prod.ext (((K.mem_dartsAt ..).mp hd).trans
        ((K.mem_dartsAt ..).mp he).symm) heq)
  rw [K.card_dartsAt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
  have hpos := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

theorem profile_euler_le (hreg : K.Regular) (hd : K.face d₀ = none) (tag : V → Bool) :
    4 * (K.peelProfile tag d₀).rim.length ≤ (K.peelProfile tag d₀).verticesBeforeSubtraction := by
  have he := K.euler_interior_add_four_mul_boundary hreg
  rw [peelProfile_rim_length, peelProfile, Profile.verticesBeforeSubtraction]
  change _ ≤ 6 + 2 * K.surplus + ((K.boundaryWord tag d₀).map (fun x => id (x / 2))).sum
  rw [K.sum_word_map_degree tag d₀ hd id]
  simp only [id_eq]
  omega

noncomputable def inwardDarts (K : Disk V D F) (v : V) : Finset D :=
  (K.dartsAt v).filter fun d => K.tail (K.reverse d) ∈ K.interiorVertices

theorem inwardDarts_le (hb : 3 ≤ K.boundaryLength) {v : V} (hv : K.OnBoundary v) :
    (K.inwardDarts v).card ≤ min K.interiorVertices.card (K.degree v - 2) := by
  classical
  apply le_min
  · apply Finset.card_le_card_of_injOn (fun d => K.tail (K.reverse d))
    · intro d h
      exact (Finset.mem_filter.mp h).2
    · intro d hd e he heq
      exact K.unique_dart (Prod.ext
        (((K.mem_dartsAt ..).mp (Finset.mem_filter.mp hd).1).trans
          ((K.mem_dartsAt ..).mp (Finset.mem_filter.mp he).1).symm) heq)
  · obtain ⟨d, rfl, hd⟩ := hv
    let e := (K.next^[K.boundaryLength - 1]) d
    have het : K.tail (K.reverse e) = K.tail d := by rw [K.reverse_prevOuter hd, K.tail_spoke]
    have hde : d ≠ K.reverse e := outer_darts_distinct hd hb
    let S : Finset D := {d, K.reverse e}
    have hcard : S.card = 2 := Finset.card_pair hde
    have hsub : K.inwardDarts (K.tail d) ∪ S ⊆ K.dartsAt (K.tail d) := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact (Finset.mem_filter.mp hf).1
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact (K.mem_dartsAt ..).mpr rfl
        · exact (K.mem_dartsAt ..).mpr het
    have hdisj : Disjoint (K.inwardDarts (K.tail d)) S := by
      refine Finset.disjoint_left.mpr fun f hf hS => ?_
      have hnb := (K.mem_interiorVertices _).mp (Finset.mem_filter.mp hf).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hnb (onBoundary_head_of_outer hd)
      · rw [K.reverse_involutive] at hnb
        exact hnb ⟨e, rfl, (K.face_iterate ..).trans hd⟩
    have ht := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, K.card_dartsAt, hcard] at ht
    omega

noncomputable def inducedDarts (K : Disk V D F) (S : Finset V) : Finset D :=
  Finset.univ.filter fun d => K.tail d ∈ S ∧ K.tail (K.reverse d) ∈ S

omit [DecidableEq F] in
theorem inducedDarts_le_simple (S : Finset V) :
    (K.inducedDarts S).card ≤ S.card * (S.card - 1) := by
  classical
  let A := (Finset.univ : Finset D).filter fun d => K.tail (K.reverse d) ∈ S
  have hsum : (∑ v ∈ S, (A.filter fun d => K.tail d = v).card) =
      (K.inducedDarts S).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext d
    simp [A, inducedDarts, and_comm]
  rw [← hsum]
  calc
    _ ≤ ∑ _ ∈ S, (S.card - 1) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.card_erase_of_mem hv]
      apply Finset.card_le_card_of_injOn (fun d => K.tail (K.reverse d))
      · intro d hd
        obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_erase.mpr ⟨fun h => K.endpoints_ne d (ht.trans h.symm),
          (Finset.mem_filter.mp hm).2⟩
      · intro d hd e he h
        exact K.unique_dart (Prod.ext ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm) h)
    _ = _ := by simp

theorem interior_degree_sum (hreg : K.Regular) :
    5 * K.interiorVertices.card =
      (K.inducedDarts K.interiorVertices).card + ∑ v ∈ K.boundaryVertices, (K.inwardDarts v).card := by
  classical
  let I := K.interiorVertices
  let B := K.boundaryVertices
  let A := (Finset.univ : Finset D).filter fun d => K.tail (K.reverse d) ∈ I
  have hA : A.card = 5 * I.card := by
    let T := (Finset.univ : Finset D).filter fun d => K.tail d ∈ I
    have he : A.card = T.card := by
      refine Finset.card_nbij K.reverse ?_ K.reverse.injective.injOn ?_
      · intro d h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
      · intro d h
        refine ⟨K.reverse d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, K.reverse_involutive d⟩
        rw [K.reverse_involutive]
        exact (Finset.mem_filter.mp h).2
    rw [he]
    change ((Finset.univ : Finset D).filter (fun d => K.tail d ∈ I)).card = _
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    change ∑ v ∈ I, K.degree v = _
    rw [Finset.sum_const_nat (fun v hv => hreg.1 v ((K.mem_interiorVertices _).mp hv)), Nat.mul_comm]
  have h₁ : (A.filter fun d => K.tail d ∈ B).card =
      ∑ v ∈ B, (K.inwardDarts v).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ext d
    simp [I, A, inwardDarts, and_comm]
  have h₂ : A.filter (fun d => ¬ K.tail d ∈ B) = K.inducedDarts I := by
    ext d
    simp only [A, inducedDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    have h : K.tail d ∈ I ↔ ¬ K.tail d ∈ B := Finset.mem_compl
    rw [h, and_comm]
  have ht := Finset.card_filter_add_card_filter_not (s := A) (fun d => K.tail d ∈ B)
  rw [h₁, h₂, hA] at ht
  exact ht.symm.trans (Nat.add_comm ..)

theorem peelProfile_viable (bound : LowerBridge.InducedDartBound) (hreg : K.Regular)
    (hd : K.face d₀ = none) (hb : 3 ≤ K.boundaryLength) (tag : V → Bool) :
    (K.peelProfile tag d₀).viable = true := by
  classical
  let p := K.peelProfile tag d₀
  let t := K.interiorVertices.card
  have hinside : p.inside = t := K.inside_profile tag d₀ hd hreg
  have hlen : p.rim.length = K.boundaryLength := peelProfile_rim_length tag
  have hc := K.card_interior_add_boundary
  change t + K.boundaryLength = Fintype.card V at hc
  have hdeg : p.rim.all (fun d => 2 ≤ d / 2 && d / 2 < p.rim.length + p.inside) = true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have he : (2 * K.degree (K.tail ((K.next^[i]) d₀)) +
        if tag (K.tail ((K.next^[i]) d₀)) then 1 else 0) / 2 =
      K.degree (K.tail ((K.next^[i]) d₀)) := by split <;> omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, he]
    refine ⟨degree_ge_two_of_outer ((K.face_iterate ..).trans hd) hb, ?_⟩
    have hlt := degree_lt_card (K := K) (K.tail ((K.next^[i]) d₀))
    rw [hlen, hinside]
    omega
  have hinduced : (K.inducedDarts K.interiorVertices).card ≤
      2 * (if t < 3 then t * (t - 1) / 2 else 3 * t - 6) := by
    split_ifs with ht
    · have hh := inducedDarts_le_simple (K := K) K.interiorVertices
      change _ ≤ t * (t - 1) at hh
      interval_cases t <;> simpa using hh
    · exact bound V D F K K.interiorVertices (by omega)
  have hcross :
      (∑ v ∈ K.boundaryVertices, (K.inwardDarts v).card) ≤
        (p.rim.map (fun c => min t (c / 2 - 2))).sum := by
    have he := K.sum_word_map_degree tag d₀ hd (fun d => min t (d - 2))
    change (p.rim.map _).sum = _ at he
    rw [he]
    exact Finset.sum_le_sum fun v hv => inwardDarts_le hb ((K.mem_boundaryVertices _).mp hv)
  have hdarts := interior_degree_sum hreg
  change 5 * t = _ at hdarts
  change p.viable = true
  unfold Profile.viable
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hlen, hinside] at hdeg
  rw [hlen, hinside]
  have he := profile_euler_le hreg hd tag
  change 4 * p.rim.length ≤ p.verticesBeforeSubtraction at he
  rw [hlen] at he
  exact ⟨⟨⟨hb, he⟩, hdeg⟩, by omega⟩

end Pentagulation.LowerBridge.Disk
