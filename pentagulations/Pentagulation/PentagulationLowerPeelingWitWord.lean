import Pentagulation.PentagulationLowerPeelingWitChild
import Pentagulation.PentagulationLowerPeelingWitDegreeSplit

/-!
# The search word of a peeling region
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval VertexCode.radialCost from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀)) (tag : V → Bool) (r : Fin (K.peelCount d₀))

noncomputable def bandMiddle : List ℕ :=
  segMiddle (K.peelProfile tag d₀).rim.tail (bandLeft hd r) (bandRight hd r)

noncomputable def bandNew : List ℕ :=
  segNew (K.fanOmits d₀) (bandLeft hd r) (bandRight hd r)

noncomputable def bandLeftCode : ℕ :=
  let v := K.linkVertex d₀ (bandLeft hd r).1
  2 * peelDegree hd hreg hprop hk r v + if tag v then 1 else 0

noncomputable def bandEndCode : ℕ :=
  let v := K.linkVertex d₀ (bandRight hd r).1
  2 * peelDegree hd hreg hprop hk r v + if tag v then 1 else 0

noncomputable def bandSpent : ℕ :=
  if hs : ¬ BandSingle hd r then (peelChild hd hreg hprop hk r hs).surplus else 0

include hreg hprop hk in
theorem bandMiddle_length :
    (bandMiddle hd tag r).length = (bandRight hd r).2 - (bandLeft hd r).2 - 1 := by
  have B := band_spec hreg hprop hd hk r
  simp only [bandMiddle, segMiddle, List.length_take, List.length_drop, List.length_tail,
    peelProfile_rim_length]
  have := B.old_bound
  omega

theorem bandNew_length :
    (bandNew hd r).length = (bandRight hd r).1 - (bandLeft hd r).1 - 1 := by
  simp [bandNew, segNew, interval, Nat.sub_sub]

include hreg hprop hk in
theorem band_single_iff :
    single (bandMiddle hd tag r) (bandNew hd r) = true ↔ BandSingle hd r := by
  have B := band_spec hreg hprop hd hk r
  have h₁ := B.link_lt
  have h₂ := B.old_lt
  simp only [single, Bool.and_eq_true, List.isEmpty_iff, ← List.length_eq_zero_iff,
    bandMiddle_length hd hreg hprop hk, bandNew_length, BandSingle, PeelBand.Single]
  omega

include hreg hprop hk in
private theorem bandMiddle_get {i : ℕ} (hi : i < (bandMiddle hd tag r).length) :
    (bandMiddle hd tag r)[i] =
      2 * K.degree (K.tail ((K.next^[(bandLeft hd r).2 + 2 + i]) d₀)) +
        if tag (K.tail ((K.next^[(bandLeft hd r).2 + 2 + i]) d₀)) then 1 else 0 := by
  have hil := hi
  rw [bandMiddle_length hd hreg hprop hk] at hil
  have hb := (band_spec hreg hprop hd hk r).old_bound
  simp only [bandMiddle, segMiddle, List.getElem_take, List.getElem_drop]
  have hidx : (bandLeft hd r).2 + 1 + i + 1 < K.boundaryLength := by omega
  have hlen : (bandLeft hd r).2 + 1 + i < (K.peelProfile tag d₀).rim.tail.length := by
    rw [List.length_tail, peelProfile_rim_length]
    omega
  rw [← getElem!_pos (K.peelProfile tag d₀).rim.tail _ hlen, peelProfile_tail_get tag hidx,
    show (bandLeft hd r).2 + 1 + i + 1 = (bandLeft hd r).2 + 2 + i by omega]

include hreg hprop hk in
private theorem bandNew_get {i : ℕ} (hi : i < (bandNew hd r).length) :
    (bandNew hd r)[i] = 2 * (5 - if K.Radial d₀ (K.linkVertex d₀ ((bandRight hd r).1 - 1 - i))
      then 1 else 0) := by
  classical
  let j := (bandRight hd r).1 - 1 - i
  have hb := (band_spec hreg hprop hd hk r).link_le
  have hil := hi
  rw [bandNew_length] at hil
  have h₁ : 1 ≤ j := by dsimp [j]; omega
  have h₂ : j < K.linkLen d₀ := by dsimp [j]; omega
  have hget : (interval ((bandLeft hd r).1 + 1) (bandRight hd r).1).reverse[i]'(by
    simpa [bandNew, segNew] using hi) = j := by
    rw [List.getElem_reverse]
    simp only [interval, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    dsimp [j]
    omega
  simp only [bandNew, segNew, List.getElem_map, hget]
  change 10 - VertexCode.radialCost (!(K.fanOmits d₀).contains j) =
    2 * (5 - if K.Radial d₀ (K.linkVertex d₀ j) then 1 else 0)
  by_cases hrad : K.Radial d₀ (K.linkVertex d₀ j)
  · have hn : ¬ j ∈ K.fanOmits d₀ := fun hm => (mem_fanOmits.mp hm).2.2 hrad
    simp [hn, hrad, VertexCode.radialCost]
  · have hj : j ∈ K.fanOmits d₀ := mem_fanOmits.mpr ⟨h₁, h₂, hrad⟩
    simp [hj, hrad, VertexCode.radialCost]

theorem peelChild_word (hb : 3 ≤ K.boundaryLength) (hs : ¬ BandSingle hd r) :
    (peelChild hd hreg hprop hk r hs).boundaryWord (peelChildTag hd hreg hprop hk r hs tag)
      (peelChildStart hd hreg hprop hk r hs) =
      (splitChild (bandMiddle hd tag r) (bandNew hd r) (bandLeftCode hd hreg hprop hk tag r)
        (bandEndCode hd hreg hprop hk tag r) (bandSpent hd hreg hprop hk r)).rim := by
  let R := childRegion hd hreg hprop hk r hs
  let a := bandLeft hd r
  let b := bandRight hd r
  let g := b.2 - a.2
  let N := PeelBand.length a b
  have B := band_spec hreg hprop hd hk r
  have hold : a.2 < b.2 := B.old_lt
  have hg : 0 < g := Nat.sub_pos_of_lt hold
  have hB₁ : a.1 < b.1 := B.link_lt
  have hB₂ : b.1 ≤ K.linkLen d₀ := B.link_le
  have hmid : (bandMiddle hd tag r).length = g - 1 := bandMiddle_length hd hreg hprop hk tag r
  have hnew : (bandNew hd r).length = b.1 - a.1 - 1 := bandNew_length hd r
  have hlen := peelChild_length hd hreg hprop hk r hs
  change (peelChild hd hreg hprop hk r hs).boundaryLength = N at hlen
  have hword := peelProfile_rim_length (K := peelChild hd hreg hprop hk r hs)
    (d₀ := peelChildStart hd hreg hprop hk r hs) (peelChildTag hd hreg hprop hk r hs tag)
  change ((peelChild hd hreg hprop hk r hs).boundaryWord
    (peelChildTag hd hreg hprop hk r hs tag) (peelChildStart hd hreg hprop hk r hs)).length = _ at hword
  apply List.ext_getElem
  · rw [hword, hlen]
    simp only [splitChild, List.length_append, List.length_cons, hmid, hnew]
    dsimp only [N, PeelBand.length, g]
    omega
  · intro i hi hi'
    have hiN : i < N := by rwa [hword, hlen] at hi
    let t : Fin N := ⟨i, hiN⟩
    let v := R.side.tail (R.side.fenceDart t)
    have hv : v.val = K.tail (R.fence.dart t) := rfl
    have hcode :
        2 * peelDegree hd hreg hprop hk r v.val + (if peelChildTag hd hreg hprop hk r hs tag v then 1 else 0)
        = (splitChild (bandMiddle hd tag r) (bandNew hd r)
          (bandLeftCode hd hreg hprop hk tag r) (bandEndCode hd hreg hprop hk tag r)
          (bandSpent hd hreg hprop hk r)).rim[i]'hi' := by
      simp only [splitChild, List.cons_append]
      by_cases hl : i < g
      · have hv' : v.val = K.tail ((K.next^[a.2 + 1 + i]) d₀) := hv.trans
          (congrArg K.tail (R.old_dart t hl))
        have hvb : K.OnBoundary v.val := ⟨_, hv'.symm, (K.face_iterate ..).trans hd⟩
        have htag : peelChildTag hd hreg hprop hk r hs tag v = tag v.val := by
          simp [peelChildTag, hvb]
        rw [htag]
        rcases i with _ | i
        · simp only [List.getElem_cons_zero, bandLeftCode]
          rw [hv', Nat.add_zero, ← B.left_eq]
        · have hh₁ : a.2 + 1 < a.2 + 1 + (i+1) := by omega
          have hh₂ : a.2 + 1 + (i+1) < b.2 + 1 := by dsimp [g] at hl; omega
          have hml : i < (bandMiddle hd tag r).length := by omega
          simp only [List.getElem_cons_succ, List.getElem_append_left hml]
          rw [bandMiddle_get hd hreg hprop hk tag r hml, hv',
            peelDegree_middle_old hd hreg hprop hk hb hh₁ hh₂]
          rw [show a.2 + 1 + (i + 1) = (bandLeft hd r).2 + 2 + i by
            change a.2 + 1 + (i + 1) = a.2 + 2 + i
            omega]
      · have hv' : v.val = K.linkVertex d₀ (b.1 - (i - g)) := by
          rw [hv, R.link_dart t (by change g ≤ i; omega)]
          change K.dvert d₀ _ = K.dvert d₀ (K.linkLen d₀ - (b.1 - (i - g)))
          have hsize := hiN
          dsimp [N, PeelBand.length] at hsize
          congr 1
          change K.linkLen d₀ - b.1 + (i - g) = _
          dsimp [g]
          omega
        have hipos : 0 < i := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        have hj : (bandMiddle hd tag r).length ≤ j := by omega
        simp only [List.getElem_cons_succ, List.getElem_append_right hj]
        by_cases hj₀ : j + 1 = g
        · have hzero : j - (bandMiddle hd tag r).length = 0 := by omega
          simp only [hzero, List.getElem_cons_zero, bandEndCode]
          have he : b.1 - (j + 1 - g) = b.1 := by omega
          have hvb : K.OnBoundary v.val := ⟨_, by rw [hv', he, B.right_eq], (K.face_iterate ..).trans hd⟩
          have htag : peelChildTag hd hreg hprop hk r hs tag v = tag v.val := by
            simp [peelChildTag, hvb]
          rw [htag, hv', he]
        · let ℓ := j - (bandMiddle hd tag r).length - 1
          have hℓ : j - (bandMiddle hd tag r).length = ℓ + 1 := by dsimp [ℓ]; omega
          simp only [hℓ, List.getElem_cons_succ]
          have hli : ℓ < (bandNew hd r).length := by
            dsimp [ℓ, N, PeelBand.length] at hiN ⊢
            omega
          rw [bandNew_get hd hreg hprop hk r hli]
          have he : b.1 - (j + 1 - g) = b.1 - 1 - ℓ := by dsimp [ℓ]; omega
          have hv₁ : a.1 < b.1 - (j + 1 - g) := by dsimp [N, PeelBand.length] at hiN; omega
          have hv₂ : b.1 - (j + 1 - g) < b.1 := by omega
          have hn : ¬ K.OnBoundary v.val := by rw [hv']; exact B.between _ hv₁ hv₂
          have htag : peelChildTag hd hreg hprop hk r hs tag v = false := by
            simp [peelChildTag, hn]
          simp only [htag, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [hv', peelDegree_middle_link hd hreg hprop hk hb hv₁ hv₂, he]
    have ht := Fence.Side.disk_outer_iterate R.side (childLength_ge_three hd hreg hprop hk r hs) hiN
    have hstart : (((peelChild hd hreg hprop hk r hs).next)^[i])
        (peelChildStart hd hreg hprop hk r hs) = R.side.fenceDart t := ht
    simp only [boundaryWord, List.getElem_map, List.getElem_range, hstart, peelChild_degree]
    exact hcode

end Pentagulation.LowerBridge.Disk
