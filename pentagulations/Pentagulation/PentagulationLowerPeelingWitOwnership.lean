import Pentagulation.PentagulationLowerPeelingWitPartition

/-!
# Unique ownership of the faces and of the surviving edges
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

include hreg hprop hk in
private theorem peelFence_disjoint_of_lt {r s : Fin (K.peelCount d₀)} (hrs : r < s)
    (R : BandRegion hd r) (S : BandRegion hd s)
    (t : Fin (PeelBand.length (bandLeft hd r) (bandRight hd r)))
    (u : Fin (PeelBand.length (bandLeft hd s) (bandRight hd s))) :
    R.fence.dart t ≠ S.fence.dart u := by
  obtain ⟨hlink, hold⟩ := bandRight_le_bandLeft hreg hprop hd hk hrs
  have Bt := band_spec hreg hprop hd hk r
  have Bu := band_spec hreg hprop hd hk s
  let i := (bandLeft hd r).2 + 1 + t.val
  let j := (bandLeft hd s).2 + 1 + u.val
  let n := K.linkLen d₀ - (bandRight hd r).1 + (t.val - ((bandRight hd r).2 - (bandLeft hd r).2))
  let m := K.linkLen d₀ - (bandRight hd s).1 + (u.val - ((bandRight hd s).2 - (bandLeft hd s).2))
  have hi (ht : t.val < (bandRight hd r).2 - (bandLeft hd r).2) : i < K.boundaryLength := by
    have := Bt.old_bound
    dsimp [i]
    omega
  have hj (hu : u.val < (bandRight hd s).2 - (bandLeft hd s).2) : j < K.boundaryLength := by
    have := Bu.old_bound
    dsimp [j]
    omega
  have hn : n < K.linkLen d₀ - (bandLeft hd r).1 := by
    have ht := t.isLt
    have h₁ := Bt.link_le
    have h₂ := Bt.link_lt
    have h₃ := Bt.old_lt
    dsimp [PeelBand.length] at ht
    dsimp [n]
    omega
  have hm : m < K.linkLen d₀ - (bandLeft hd s).1 := by
    have hu := u.isLt
    have h₁ := Bu.link_le
    have h₂ := Bu.link_lt
    have h₃ := Bu.old_lt
    dsimp [PeelBand.length] at hu
    dsimp [m]
    omega
  by_cases ht : t.val < (bandRight hd r).2 - (bandLeft hd r).2
  · rw [R.old_dart t ht]
    by_cases hu : u.val < (bandRight hd s).2 - (bandLeft hd s).2
    · rw [S.old_dart u hu]
      intro he
      have eq := congrArg Fin.val (K.boundary_tail_inj d₀ hd (a₁ := ⟨i, hi ht⟩)
        (a₂ := ⟨j, hj hu⟩) (congrArg K.tail he))
      change i = j at eq
      dsimp [i, j] at eq
      omega
    · rw [S.link_dart u (by omega)]
      intro he
      exact K.face_down_ne_none hreg hd hk (n := m) (by omega)
        ((congrArg K.face he).symm.trans ((K.face_iterate d₀ i).trans hd))
  · rw [R.link_dart t (by omega)]
    by_cases hu : u.val < (bandRight hd s).2 - (bandLeft hd s).2
    · rw [S.old_dart u hu]
      intro he
      exact K.face_down_ne_none hreg hd hk (n := n) (by omega)
        ((congrArg K.face he).trans ((K.face_iterate d₀ j).trans hd))
    · rw [S.link_dart u (by omega)]
      intro he
      have eq : n = m :=
        K.dvert_inj hreg hprop hd hk (by omega) (by omega) (congrArg K.tail he)
      dsimp [n] at eq
      omega

theorem peelTakes_unique {r s : Fin (K.peelCount d₀)} {f : Option F}
    (hr : PeelTakes hd hreg hprop hk r f) (hs : PeelTakes hd hreg hprop hk s f) : r = s := by
  have key {r s : Fin (K.peelCount d₀)} (hrs : r < s)
      (hr : PeelTakes hd hreg hprop hk r f) (hs : PeelTakes hd hreg hprop hk s f) : False := by
    obtain ⟨hr', hr⟩ := hr
    obtain ⟨hs', hs⟩ := hs
    let R := peelRegion hd hreg hprop hk r hr'
    let S := peelRegion hd hreg hprop hk s hs'
    exact sides_disjoint R.side S.side R.outer S.outer (peelFence_disjoint_of_lt hd hreg hprop hk hrs R S)
      (fun t => S.avoids_exceptional (R.fence_exceptional (band_spec hreg hprop hd hk r) hreg hd hk t))
      (fun t => R.avoids_exceptional (S.fence_exceptional (band_spec hreg hprop hd hk s) hreg hd hk t))
      f ⟨hr, hs⟩
  rcases lt_trichotomy r s with h | h | h
  · exact (key h hr hs).elim
  · exact h
  · exact (key h hs hr).elim

/-- The unique old dart of a single-edge region. -/
noncomputable def singleDart (r : Fin (K.peelCount d₀)) : D :=
  (K.next^[(bandLeft hd r).2 + 1]) d₀

/-- An edge survives in a region when one of its faces is selected, or when it
is the unique edge of a single-edge region. -/
def PeelKeeps (r : Fin (K.peelCount d₀)) (d : D) : Prop :=
  PeelTakes hd hreg hprop hk r (K.face d) ∨ PeelTakes hd hreg hprop hk r (K.face (K.reverse d)) ∨
    BandSingle hd r ∧ (d = singleDart hd r ∨ K.reverse d = singleDart hd r)

theorem peelKeeps_reverse_iff {r : Fin (K.peelCount d₀)} {d : D} :
    PeelKeeps hd hreg hprop hk r (K.reverse d) ↔ PeelKeeps hd hreg hprop hk r d := by
  unfold PeelKeeps
  rw [K.reverse_involutive]
  tauto

theorem peelKeeps_iff_side {r : Fin (K.peelCount d₀)} (hs : ¬ BandSingle hd r) {d : D} :
    PeelKeeps hd hreg hprop hk r d ↔ (peelRegion hd hreg hprop hk r hs).side.keeps d := by
  let R := peelRegion hd hreg hprop hk r hs
  constructor
  · rintro (⟨h, hd'⟩ | ⟨h, hd'⟩ | ⟨h, _⟩)
    · exact Or.inl hd'
    · have hkeep : R.side.keeps (K.reverse d) := Or.inl hd'
      have hke := R.side.keeps_reverse _ hkeep
      rw [K.reverse_involutive] at hke
      exact hke
    · exact (hs h).elim
  · rintro (hf | ⟨i, hi⟩)
    · exact Or.inl ⟨hs, hf⟩
    · exact Or.inr (Or.inl ⟨hs, hi ▸ R.side.takes_backward i⟩)

include hreg hprop hk in
private theorem exceptional_single (r : Fin (K.peelCount d₀)) (hs : BandSingle hd r) :
    K.PeelExceptional d₀ (K.face (singleDart hd r)) ∧
      K.PeelExceptional d₀ (K.face (K.reverse (singleDart hd r))) := by
  have B := band_spec hreg hprop hd hk r
  refine ⟨Or.inl ((K.face_iterate ..).trans hd), ?_⟩
  unfold singleDart
  rw [← B.single_reverse_down hs, K.reverse_involutive]
  have h₁ := B.link_le
  have h₂ := B.link_lt
  exact exceptional_face_down hreg hd hk (by omega)

theorem peelKeeps_unique {r s : Fin (K.peelCount d₀)} {d : D}
    (hr : PeelKeeps hd hreg hprop hk r d) (hs : PeelKeeps hd hreg hprop hk s d) : r = s := by
  have cross {r s : Fin (K.peelCount d₀)} {d : D} (hr : PeelTakes hd hreg hprop hk r (K.face d))
      (hs : PeelTakes hd hreg hprop hk s (K.face (K.reverse d))) : r = s := by
    obtain ⟨hr', ht⟩ := hr
    let R := peelRegion hd hreg hprop hk r hr'
    by_cases hseam : R.fence.OnSeam d
    · rcases hseam with ⟨t, he⟩ | ⟨t, he⟩
      · exact (R.side.not_takes_forward t (he ▸ ht)).elim
      · have hexc := R.fence_exceptional (band_spec hreg hprop hd hk r) hreg hd hk t
        exact (peelTakes_avoids hd hreg hprop hk (he ▸ hexc) hs).elim
    · exact peelTakes_unique hd hreg hprop hk
        ⟨hr', (R.side.takes_reverse_iff_of_off d hseam).mpr ht⟩ hs
  have cross' {r s : Fin (K.peelCount d₀)} {d : D}
      (hr : BandSingle hd r) (he : d = singleDart hd r ∨ K.reverse d = singleDart hd r)
      (hs : PeelTakes hd hreg hprop hk s (K.face d) ∨
        PeelTakes hd hreg hprop hk s (K.face (K.reverse d))) : False := by
    have hf := exceptional_single hd hreg hprop hk r hr
    rcases he with rfl | he
    · exact hs.elim (peelTakes_avoids hd hreg hprop hk hf.1) (peelTakes_avoids hd hreg hprop hk hf.2)
    · have he' : d = K.reverse (singleDart hd r) := by rw [← he, K.reverse_involutive]
      rw [he', K.reverse_involutive] at hs
      exact hs.elim (peelTakes_avoids hd hreg hprop hk hf.2) (peelTakes_avoids hd hreg hprop hk hf.1)
  unfold PeelKeeps at hr hs
  rcases hr with hr | hr | ⟨hr, her⟩ <;> rcases hs with hs | hs | ⟨hs, hes⟩
  · exact peelTakes_unique hd hreg hprop hk hr hs
  · exact cross hr hs
  · exact (cross' hs hes (Or.inl hr)).elim
  · exact (cross hs hr).symm
  · exact peelTakes_unique hd hreg hprop hk hr hs
  · exact (cross' hs hes (Or.inr hr)).elim
  · exact (cross' hr her (Or.inl hs)).elim
  · exact (cross' hr her (Or.inr hs)).elim
  · have hout (t : Fin (K.peelCount d₀)) : K.face (singleDart hd t) = none :=
      (K.face_iterate ..).trans hd
    have hrodd (t : Fin (K.peelCount d₀)) (ht : BandSingle hd t) :
        K.face (K.reverse (singleDart hd t)) ≠ none := by
      have B := band_spec hreg hprop hd hk t
      have h₁ := B.link_le
      have h₂ := B.link_lt
      unfold singleDart
      rw [← B.single_reverse_down ht, K.reverse_involutive]
      exact K.face_down_ne_none hreg hd hk (by omega)
    have he : singleDart hd r = singleDart hd s := by
      rcases her with he | he <;> rcases hes with he' | he'
      · exact he.symm.trans he'
      · exact (hrodd r hr (by rw [← he, he', hout])).elim
      · exact (hrodd s hs (by rw [← he', he, hout])).elim
      · exact he.symm.trans he'
    have B₁ := band_spec hreg hprop hd hk r
    have B₂ := band_spec hreg hprop hd hk s
    have he' := congrArg Fin.val (K.boundary_tail_inj d₀ hd
      (a₁ := ⟨(bandLeft hd r).2+1, by have := B₁.old_bound; have := B₁.old_lt; omega⟩)
      (a₂ := ⟨(bandLeft hd s).2+1, by have := B₂.old_bound; have := B₂.old_lt; omega⟩)
      (congrArg K.tail he))
    change (bandLeft hd r).2 + 1 = (bandLeft hd s).2 + 1 at he'
    rcases lt_trichotomy r s with h | h | h
    · have := (bandRight_le_bandLeft hreg hprop hd hk h).2
      have := B₁.old_lt
      omega
    · exact h
    · have := (bandRight_le_bandLeft hreg hprop hd hk h).2
      have := B₂.old_lt
      omega

end Pentagulation.LowerBridge.Disk
