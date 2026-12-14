import Pentagulation.PentagulationLowerPeelingWitDegree

/-!
# Degree split on the band boundaries
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

noncomputable def encounterAt (j : ℕ) : ℕ × ℕ := (K.encounters d₀ hd)[j]!

theorem encounterAt_mem {j : ℕ} (hj : j ≤ K.peelCount d₀) :
    encounterAt hd j ∈ K.encounters d₀ hd := by
  have hJ : j < (K.encounters d₀ hd).length := by
    rw [encounters_length]
    exact Nat.lt_succ_of_le hj
  rw [encounterAt, getElem!_pos (K.encounters d₀ hd) j hJ]
  exact List.getElem_mem _

include hreg hprop hk in
theorem encounterAt_old_lt {i j : ℕ} (hij : i < j) (hj : j ≤ K.peelCount d₀) :
    (encounterAt hd i).2 < (encounterAt hd j).2 := by
  have hJ : j < (K.encounters d₀ hd).length := by
    rw [encounters_length]
    exact Nat.lt_succ_of_le hj
  have hi : i < (K.encounters d₀ hd).length := by omega
  unfold encounterAt
  rw [getElem!_pos (K.encounters d₀ hd) i hi, getElem!_pos (K.encounters d₀ hd) j hJ]
  exact (encounters_pairwise_old hreg hprop hd hk).rel_getElem_of_lt hi hJ hij

include hreg hprop hk in
theorem boundary_middle_off_link {r : Fin (K.peelCount d₀)} {j : ℕ}
    (hl : (bandLeft hd r).2 + 1 < j) (hr : j < (bandRight hd r).2 + 1) :
    ∀ i ≤ K.linkLen d₀, K.linkVertex d₀ i ≠ K.tail ((K.next^[j]) d₀) := by
  intro i hi he
  have ho : K.OnBoundary (K.linkVertex d₀ i) := ⟨_, he.symm, (K.face_iterate ..).trans hd⟩
  obtain ⟨z, hz, hzi⟩ := exists_mem_encounters hd hi ho
  obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp hz
  have henc : encounterAt hd n = z := by rw [encounterAt, getElem!_pos (K.encounters d₀ hd) n hn, hget]
  have hcount : n ≤ K.peelCount d₀ := by
    rw [encounters_length] at hn
    exact Nat.le_of_lt_succ hn
  have hspec := encounter_mem_spec hreg hprop hd hk hz
  have hje : j = z.2 + 1 := congrArg Fin.val (K.boundary_tail_inj d₀ hd
    (a₁ := ⟨j, by have := (band_spec hreg hprop hd hk r).old_bound; omega⟩)
    (a₂ := ⟨z.2 + 1, hspec.2.1⟩) (he.symm.trans (hzi ▸ hspec.2.2)))
  have hje' : j = (encounterAt hd n).2 + 1 := by rwa [henc]
  change (encounterAt hd r.val).2 + 1 < j at hl
  change j < (encounterAt hd (r.val+1)).2 + 1 at hr
  have hrbound : r.val + 1 ≤ K.peelCount d₀ := r.isLt
  rcases lt_trichotomy n r.val with h | h | h
  · have := encounterAt_old_lt hd hreg hprop hk h (by omega)
    omega
  · rw [h] at hje'
    omega
  · rcases lt_or_eq_of_le (show r.val + 1 ≤ n by omega) with h' | h'
    · have := encounterAt_old_lt hd hreg hprop hk h' hcount
      omega
    · rw [← h'] at hje'
      omega

theorem peelDegree_middle_old (hb : 3 ≤ K.boundaryLength) {r : Fin (K.peelCount d₀)} {j : ℕ}
    (hl : (bandLeft hd r).2 + 1 < j) (hr : j < (bandRight hd r).2 + 1) :
    peelDegree hd hreg hprop hk r (K.tail ((K.next^[j]) d₀)) =
      K.degree (K.tail ((K.next^[j]) d₀)) := by
  let v := K.tail ((K.next^[j]) d₀)
  have hs : j < K.boundaryLength := by have := (band_spec hreg hprop hd hk r).old_bound; omega
  have hv : v ≠ K.tail d₀ := K.tail_next_iter_ne_pivot hd (by omega) hs
  have ho : K.OnBoundary v := ⟨_, rfl, (K.face_iterate ..).trans hd⟩
  have hrad : ¬ K.Radial d₀ v := by
    rintro ⟨d, ht, hh⟩
    obtain ⟨l, hl', he⟩ := K.exists_turn_pow d₀ d ht
    change K.spoke d₀ l = d at he
    have hle : K.above d₀ l ≤ K.linkLen d₀ := K.above_anti (Nat.zero_le l)
    have hf := boundary_middle_off_link hd hreg hprop hk hl hr
      (K.linkLen d₀ - K.above d₀ l) (Nat.sub_le ..)
    rw [linkVertex, Nat.sub_sub_self hle, dvert_above hreg hd hk hl', he] at hf
    exact hf hh
  have hsum := peelDegree_sum hd hreg hprop hk hb hv {r} (by
    intro s h
    simp only [Finset.mem_singleton]
    rcases (peelsAt_iff_boundary hd hreg hprop hk (Or.inl ho)).mp h with
      ⟨t, ht₁, ht₂, htv⟩ | ⟨i, hi₁, hi₂, hiv⟩
    · have hidx : t < K.boundaryLength := by have := (band_spec hreg hprop hd hk s).old_bound; omega
      have hte : t = j := congrArg Fin.val (K.boundary_tail_inj d₀ hd
        (a₁ := ⟨t, hidx⟩) (a₂ := ⟨j, hs⟩) htv)
      rcases lt_trichotomy s r with h | h | h
      · have := (bandRight_le_bandLeft hreg hprop hd hk h).2
        omega
      · exact h
      · have := (bandRight_le_bandLeft hreg hprop hd hk h).2
        omega
    · exact (boundary_middle_off_link hd hreg hprop hk hl hr i (by
        have := (band_spec hreg hprop hd hk s).link_le; omega) hiv).elim)
  simpa [hrad] using hsum

theorem peelDegree_middle_link (hb : 3 ≤ K.boundaryLength) {r : Fin (K.peelCount d₀)} {i : ℕ}
    (hl : (bandLeft hd r).1 < i) (hr : i < (bandRight hd r).1) :
    peelDegree hd hreg hprop hk r (K.linkVertex d₀ i) =
      5 - if K.Radial d₀ (K.linkVertex d₀ i) then 1 else 0 := by
  let v := K.linkVertex d₀ i
  have B := band_spec hreg hprop hd hk r
  have hi := B.link_le
  have hv : v ≠ K.tail d₀ := K.dvert_ne_pivot hreg hd hk (Nat.sub_le ..)
  have hn := B.between i hl hr
  have hsum := peelDegree_sum hd hreg hprop hk hb hv {r} (by
    intro s h
    simp only [Finset.mem_singleton]
    rcases (peelsAt_iff_boundary hd hreg hprop hk
      (Or.inr ⟨K.linkLen d₀ - i, Nat.sub_le .., rfl⟩)).mp h with
      ⟨j, _, _, hjv⟩ | ⟨j, hj₁, hj₂, hjv⟩
    · exact (hn ⟨_, hjv, (K.face_iterate ..).trans hd⟩).elim
    · have hje := K.linkVertex_inj hreg hprop hd hk (by
        have := (band_spec hreg hprop hd hk s).link_le; omega) (by omega) hjv
      rcases lt_trichotomy s r with h | h | h
      · have := (bandRight_le_bandLeft hreg hprop hd hk h).1
        omega
      · exact h
      · have := (bandRight_le_bandLeft hreg hprop hd hk h).1
        omega)
  simpa [hreg.1 v hn] using hsum

theorem peelsAt_joint_iff {s : Fin (K.peelCount d₀)} {j : ℕ} (hj : j ≤ K.peelCount d₀) :
    PeelsAt hd hreg hprop hk s (K.linkVertex d₀ (encounterAt hd j).1) ↔
      s.val = j ∨ s.val + 1 = j := by
  have hjv := encounter_mem_spec hreg hprop hd hk (encounterAt_mem hd hj)
  let u := (encounterAt hd j).2
  rw [hjv.2.2]
  have ho : K.OnBoundary (K.tail ((K.next^[u+1]) d₀)) := ⟨_, rfl, (K.face_iterate ..).trans hd⟩
  rw [peelsAt_iff_boundary hd hreg hprop hk (Or.inl ho)]
  have B := band_spec hreg hprop hd hk s
  have hs := s.isLt
  constructor
  · rintro (⟨t, ht₁, ht₂, htv⟩ | ⟨i, hi₁, hi₂, hiv⟩)
    · have hidx : t < K.boundaryLength := by have := B.old_bound; omega
      have hte : t = u + 1 := congrArg Fin.val (K.boundary_tail_inj d₀ hd
        (a₁ := ⟨t, hidx⟩) (a₂ := ⟨u + 1, hjv.2.1⟩) htv)
      have hl : (encounterAt hd s.val).2 + 1 ≤ u + 1 := hte ▸ ht₁
      have hr : u + 1 ≤ (encounterAt hd (s.val + 1)).2 + 1 := hte ▸ ht₂
      rcases lt_trichotomy j s.val with hh | hh | hh
      · have := encounterAt_old_lt hd hreg hprop hk hh hs.le
        dsimp [u] at hl
        omega
      · exact Or.inl hh.symm
      · rcases lt_or_eq_of_le (show s.val + 1 ≤ j by omega) with h' | h'
        · have := encounterAt_old_lt hd hreg hprop hk h' hj
          dsimp [u] at hr
          omega
        · exact Or.inr h'
    · exact (B.between i hi₁ hi₂ (hiv ▸ ho)).elim
  · rintro (he | he)
    · refine Or.inl ⟨u+1, ?_, ?_, rfl⟩
      · change (encounterAt hd s.val).2 + 1 ≤ _
        rw [he]
      · have := B.old_lt
        change (encounterAt hd s.val).2 < (encounterAt hd (s.val+1)).2 at this
        rw [he] at this
        dsimp [u]
        change _ ≤ (encounterAt hd (s.val+1)).2 + 1
        rw [he]
        omega
    · refine Or.inl ⟨u+1, ?_, ?_, rfl⟩
      · have := B.old_lt
        change (encounterAt hd s.val).2 < (encounterAt hd (s.val+1)).2 at this
        rw [he] at this
        change (encounterAt hd s.val).2 + 1 ≤ _
        dsimp [u]
        omega
      · change _ ≤ (encounterAt hd (s.val+1)).2 + 1
        rw [he]

theorem peelDegree_joint (hb : 3 ≤ K.boundaryLength) {j : ℕ} (hj : j ≤ K.peelCount d₀) :
    let v := K.linkVertex d₀ (encounterAt hd j).1
    (∑ r ∈ Finset.univ.filter (fun r : Fin (K.peelCount d₀) => r.val = j ∨ r.val+1 = j),
      peelDegree hd hreg hprop hk r v) = K.degree v - if K.Radial d₀ v then 1 else 0 := by
  apply peelDegree_sum hd hreg hprop hk hb (K.dvert_ne_pivot hreg hd hk (Nat.sub_le ..))
  intro r hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (peelsAt_joint_iff hd hreg hprop hk hj).mp hr⟩

end Pentagulation.LowerBridge.Disk
