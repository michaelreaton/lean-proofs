import Pentagulation.PentagulationLowerPeelingWitWord

/-!
# End codes and the degree left for the next region
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private VertexCode.radialCost interval from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀)) (tag : V → Bool)

theorem peelDegree_single (r : Fin (K.peelCount d₀)) (hs : BandSingle hd r) {v : V}
    (hv : PeelsAt hd hreg hprop hk r v) : peelDegree hd hreg hprop hk r v = 1 := by
  apply Nat.le_antisymm ?_ ((peelDegree_pos_iff hd hreg hprop hk).mpr hv)
  apply Finset.card_le_one_iff.mpr
  intro d e hd' he'
  obtain ⟨htd, hkd⟩ := Finset.mem_filter.mp hd'
  obtain ⟨hte, hke⟩ := Finset.mem_filter.mp he'
  have ht := ((K.mem_dartsAt ..).mp htd).trans ((K.mem_dartsAt ..).mp hte).symm
  have single {d : D} (h : PeelKeeps hd hreg hprop hk r d) :
      d = singleDart hd r ∨ d = K.reverse (singleDart hd r) := by
    rcases h with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, he | he⟩
    · exact (hn hs).elim
    · exact (hn hs).elim
    · exact Or.inl he
    · exact Or.inr (by rw [← he, K.reverse_involutive])
  rcases single hkd with hd | hd <;> rcases single hke with he | he
  · exact hd.trans he.symm
  · rw [hd, he] at ht
    exact (K.endpoints_ne _ ht).elim
  · rw [hd, he] at ht
    exact (K.endpoints_ne _ ht.symm).elim
  · exact hd.trans he.symm

theorem peelDegree_nonsingle (r : Fin (K.peelCount d₀)) (hs : ¬ BandSingle hd r) {v : V}
    (hv : K.OnBoundary v) (hkeep : PeelsAt hd hreg hprop hk r v) :
    2 ≤ peelDegree hd hreg hprop hk r v := by
  let R := childRegion hd hreg hprop hk r hs
  obtain ⟨d, hkd, htd⟩ := hkeep
  let x : R.side.Verts := ⟨v, d, (peelKeeps_iff_side hd hreg hprop hk hs).mp hkd, htd⟩
  have hf : v ∈ Set.range (K.tail ∘ R.fence.dart) := by
    by_contra h
    exact R.side.not_keepsVertex_of_onBoundary R.outer hv x.property h
  obtain ⟨e, ht, he⟩ := (R.onBoundary_disk_iff (childLength_ge_three hd hreg hprop hk r hs) x).mpr hf
  have hdeg := degree_ge_two_of_outer he (by
    rw [Fence.Side.disk_boundaryLength_eq]
    exact childLength_ge_three hd hreg hprop hk r hs)
  rw [ht] at hdeg
  exact (peelChild_degree hd hreg hprop hk r hs x) ▸ hdeg

theorem joint_degree_range (r : Fin (K.peelCount d₀)) {j : ℕ}
    (hj : r.val = j ∨ r.val + 1 = j) :
    let v := K.linkVertex d₀ (encounterAt hd j).1
    (BandSingle hd r → peelDegree hd hreg hprop hk r v = 1) ∧
      (¬ BandSingle hd r → 2 ≤ peelDegree hd hreg hprop hk r v) := by
  let v := K.linkVertex d₀ (encounterAt hd j).1
  have hj' : j ≤ K.peelCount d₀ := by have := r.isLt; omega
  have hkeep := (peelsAt_joint_iff hd hreg hprop hk hj').mpr hj
  have hv : K.OnBoundary v := ⟨_,
    (encounter_mem_spec hreg hprop hd hk (encounterAt_mem hd hj')).2.2.symm,
    (K.face_iterate ..).trans hd⟩
  exact ⟨fun h => peelDegree_single hd hreg hprop hk r h hkeep,
    fun h => peelDegree_nonsingle hd hreg hprop hk r h hv hkeep⟩

noncomputable def bandRightCode (r : Fin (K.peelCount d₀)) : ℕ :=
  segRight (K.peelProfile tag d₀).rim.tail (K.fanOmits d₀) (bandRight hd r)

include hd in
theorem radial_link_last : K.Radial d₀ (K.linkVertex d₀ (K.linkLen d₀)) := by
  refine ⟨K.reverse ((K.next^[K.boundaryLength-1]) d₀), ?_, ?_⟩
  · rw [K.reverse_prevOuter hd, K.tail_spoke]
  · rw [K.reverse_involutive, K.linkVertex_last hd]

include hd hreg hk in
theorem radial_link_zero : K.Radial d₀ (K.linkVertex d₀ 0) := by
  refine ⟨d₀, rfl, ?_⟩
  rw [K.linkVertex_zero hreg hd hk, Function.iterate_one, K.facial_step]

include hd in
theorem radialCost_fanOmits {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ K.linkLen d₀) :
    VertexCode.radialCost (!(K.fanOmits d₀).contains i) =
      (if K.Radial d₀ (K.linkVertex d₀ i) then 2 else 0) := by
  by_cases hr : K.Radial d₀ (K.linkVertex d₀ i)
  · have hn : i ∉ K.fanOmits d₀ := fun h => (mem_fanOmits.mp h).2.2 hr
    simp [hn, hr, VertexCode.radialCost]
  · have hlt : i < K.linkLen d₀ := lt_of_le_of_ne hi₂ fun he => hr (by
      rw [he]
      exact radial_link_last hd)
    have hm : i ∈ K.fanOmits d₀ := mem_fanOmits.mpr ⟨hi₁, hlt, hr⟩
    simp [hm, hr, VertexCode.radialCost]

include hreg hprop hk in
theorem bandRightCode_eq (r : Fin (K.peelCount d₀)) :
    let v := K.linkVertex d₀ (bandRight hd r).1
    bandRightCode hd tag r = 2 * (K.degree v - if K.Radial d₀ v then 1 else 0) +
      if tag v then 1 else 0 := by
  let v := K.linkVertex d₀ (bandRight hd r).1
  have B := band_spec hreg hprop hd hk r
  have h₁ := B.link_lt
  have h₂ := B.link_le
  have hB := B.old_bound
  change bandRightCode hd tag r = _
  unfold bandRightCode segRight
  rw [peelProfile_tail_get _ hB, ← B.right_eq, radialCost_fanOmits hd (by omega) h₂]
  have hpos : 0 < K.degree v := by
    obtain ⟨d, h⟩ := K.tail_surjective v
    exact Finset.card_pos.mpr ⟨d, (K.mem_dartsAt ..).mpr h⟩
  change 2 * K.degree v + (if tag v then 1 else 0) - (if K.Radial d₀ v then 2 else 0) =
    2 * (K.degree v - if K.Radial d₀ v then 1 else 0) + if tag v then 1 else 0
  by_cases hr : K.Radial d₀ v <;> simp only [hr, ite_true, ite_false, Nat.sub_zero]
  split <;> omega

theorem bandLeftCode_zero (hb : 3 ≤ K.boundaryLength) :
    bandLeftCode hd hreg hprop hk tag ⟨0, by simp [peelCount]⟩ =
      (K.peelProfile tag d₀).rim.tail.head! - 2 := by
  classical
  let r : Fin (K.peelCount d₀) := ⟨0, by simp⟩
  have hsum := peelDegree_joint hd hreg hprop hk hb (j := 0) (Nat.zero_le _)
  have he : Finset.univ.filter (fun s : Fin (K.peelCount d₀) => s.val = 0 ∨ s.val + 1 = 0) = {r} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    dsimp [r]
    omega
  dsimp only at hsum
  rw [he, Finset.sum_singleton] at hsum
  have hstart : (encounterAt hd 0).1 = 0 := congrArg Prod.fst (bandLeft_zero hd)
  rw [hstart, ite_eq_left (radial_link_zero hd hreg hk)] at hsum
  have hdeg := degree_ge_two_of_outer ((K.face_iterate d₀ 1).trans hd) hb
  unfold bandLeftCode
  change 2 * peelDegree hd hreg hprop hk r (K.linkVertex d₀ (bandLeft hd 0).1) + _ = _
  rw [bandLeft_zero, hsum, K.linkVertex_zero hreg hd hk, List.head!_eq_getElem!,
    peelProfile_tail_get tag (i := 0) (by omega)]
  simp only [Nat.zero_add]
  split <;> omega

theorem bandEndCode_last (hb : 3 ≤ K.boundaryLength) (r : Fin (K.peelCount d₀))
    (hr : r.val + 1 = K.peelCount d₀) :
    bandEndCode hd hreg hprop hk tag r = bandRightCode hd tag r := by
  classical
  have he : Finset.univ.filter (fun s : Fin (K.peelCount d₀) =>
      s.val = r.val+1 ∨ s.val + 1 = r.val+1) = {r} := by
    ext s
    have := s.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hsum := peelDegree_joint hd hreg hprop hk hb (j := r.val+1) (by omega)
  dsimp only at hsum
  rw [he, Finset.sum_singleton] at hsum
  unfold bandEndCode
  rw [bandRightCode_eq hd hreg hprop hk tag r]
  change 2 * peelDegree hd hreg hprop hk r (K.linkVertex d₀ (encounterAt hd (r.val+1)).1) + _ = _
  rw [hsum]
  rfl

theorem bandJoint_degree (hb : 3 ≤ K.boundaryLength) (r s : Fin (K.peelCount d₀))
    (hrs : r.val + 1 = s.val) :
    let v := K.linkVertex d₀ (bandRight hd r).1
    peelDegree hd hreg hprop hk r v + peelDegree hd hreg hprop hk s v =
      K.degree v - if K.Radial d₀ v then 1 else 0 := by
  classical
  have he : Finset.univ.filter (fun t : Fin (K.peelCount d₀) =>
      t.val = r.val+1 ∨ t.val + 1 = r.val+1) = {r,s} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : r ≠ s := by intro h; rw [h] at hrs; omega
  have hsum := peelDegree_joint hd hreg hprop hk hb (j := r.val+1) (by have := r.isLt; omega)
  dsimp only at hsum
  rw [he, Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hsum
  exact hsum

theorem bandLeftCode_next (hb : 3 ≤ K.boundaryLength) (r s : Fin (K.peelCount d₀))
    (hrs : r.val + 1 = s.val) :
    bandLeftCode hd hreg hprop hk tag s =
      bandRightCode hd tag r - bandEndCode hd hreg hprop hk tag r + bandRightCode hd tag r % 2 := by
  have he : bandLeft hd s = bandRight hd r := by
    unfold bandLeft bandRight
    rw [hrs]
  have hdeg := bandJoint_degree hd hreg hprop hk hb r s hrs
  unfold bandLeftCode bandEndCode
  dsimp only at hdeg ⊢
  rw [he, bandRightCode_eq hd hreg hprop hk tag r]
  split <;> omega

theorem bandEnding_mem (hb : 3 ≤ K.boundaryLength) (r : Fin (K.peelCount d₀)) :
    bandEndCode hd hreg hprop hk tag r ∈
      (if r.val + 1 = K.peelCount d₀ then [bandRightCode hd tag r] else
        (interval (if single (bandMiddle hd tag r) (bandNew hd r) then 1 else 2)
          (bandRightCode hd tag r / 2)).map (fun d => 2 * d + bandRightCode hd tag r % 2)) := by
  classical
  by_cases hlast : r.val + 1 = K.peelCount d₀
  · simp [hlast, bandEndCode_last hd hreg hprop hk tag hb r hlast]
  · rw [ite_eq_right hlast]
    let v := K.linkVertex d₀ (bandRight hd r).1
    let s : Fin (K.peelCount d₀) := ⟨r.val+1, by have := r.isLt; omega⟩
    have hp : 0 < peelDegree hd hreg hprop hk s v :=
      (peelDegree_pos_iff hd hreg hprop hk).mpr
        ((peelsAt_joint_iff hd hreg hprop hk (j := r.val+1) (by have := r.isLt; omega)).mpr
          (Or.inl rfl))
    have hdeg : peelDegree hd hreg hprop hk r v + peelDegree hd hreg hprop hk s v =
        K.degree v - if K.Radial d₀ v then 1 else 0 := bandJoint_degree hd hreg hprop hk hb r s rfl
    have hright : bandRightCode hd tag r =
        2 * (peelDegree hd hreg hprop hk r v + peelDegree hd hreg hprop hk s v) +
          if tag v then 1 else 0 := by
      rw [hdeg]
      exact bandRightCode_eq hd hreg hprop hk tag r
    have hmin := joint_degree_range hd hreg hprop hk r (j := r.val + 1) (Or.inr rfl)
    have hsingle := band_single_iff hd hreg hprop hk tag r
    refine List.mem_map.mpr ⟨peelDegree hd hreg hprop hk r v, mem_interval.mpr ⟨?_, ?_⟩, ?_⟩
    · by_cases hs : BandSingle hd r
      · rw [ite_eq_left (hsingle.mpr hs)]
        exact (hmin.1 hs).ge
      · rw [ite_eq_right (mt hsingle.mp hs)]
        exact hmin.2 hs
    · rw [hright]
      split <;> omega
    · rw [hright, bandEndCode]
      change 2 * peelDegree hd hreg hprop hk r v +
        (2 * (peelDegree hd hreg hprop hk r v + peelDegree hd hreg hprop hk s v) +
          (if tag v then 1 else 0)) % 2 =
        2 * peelDegree hd hreg hprop hk r v + (if tag v then 1 else 0)
      cases tag v <;> simp

end Pentagulation.LowerBridge.Disk
