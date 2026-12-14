import Pentagulation.PentagulationLowerPeelingWitOwnership

/-!
# Vertices of the peeling regions
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open private outer_reverse_ne from Pentagulation.PentagulationLowerCutPath

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

theorem peelKeeps_off_pivot {r : Fin (K.peelCount d₀)} {d : D}
    (h : PeelKeeps hd hreg hprop hk r d) : K.tail d ≠ K.tail d₀ := by
  intro ht
  rcases h with h | h | ⟨hs, he | he⟩
  · exact peelTakes_avoids hd hreg hprop hk (exceptional_of_tail_pivot ht) h
  · exact peelTakes_avoids hd hreg hprop hk
      (exceptional_of_head_pivot (by rwa [K.reverse_involutive])) h
  · rw [he] at ht
    have hB := (band_spec hreg hprop hd hk r).old_bound
    have hlt := (band_spec hreg hprop hd hk r).old_lt
    exact K.tail_next_iter_ne_pivot hd (by omega) (by omega) ht
  · have hB := (band_spec hreg hprop hd hk r).old_bound
    have h' := congrArg (K.tail ∘ K.reverse) he
    change K.tail (K.reverse (K.reverse d)) = K.tail (K.reverse (singleDart hd r)) at h'
    rw [K.reverse_involutive, ht, singleDart, ← K.facial_step,
      ← Function.iterate_succ_apply' K.next ((bandLeft hd r).2 + 1) d₀] at h'
    have hidx : ((bandLeft hd r).2 + 1).succ < K.boundaryLength := by have := hs.2; omega
    exact K.tail_next_iter_ne_pivot hd (by omega) hidx h'.symm

theorem peelKeeps_down {i : ℕ} (hi : i < K.linkLen d₀) :
    ∃ r, PeelKeeps hd hreg hprop hk r (K.down d₀ i) := by
  let j := K.linkLen d₀ - 1 - i
  have hj : j < K.linkLen d₀ := by dsimp [j]; omega
  obtain ⟨r, hl, hu⟩ := exists_band_link hd hj
  have B := band_spec hreg hprop hd hk r
  have hb := B.link_le
  dsimp [j] at hl hu
  by_cases hs : BandSingle hd r
  · have he : K.linkLen d₀ - (bandRight hd r).1 = i := by have := hs.1; omega
    exact ⟨r, Or.inr (Or.inr ⟨hs, Or.inr (he ▸ B.single_reverse_down hs)⟩)⟩
  · exact ⟨r, Or.inr (Or.inl ⟨hs, (peelRegion hd hreg hprop hk r hs).takes_reverse_link B
      (by omega) (by omega)⟩)⟩

/-- Every edge still present after deleting the pivot is retained by one region. -/
theorem peelKeeps_cover (hb : 3 ≤ K.boundaryLength) {d : D} (ht : K.tail d ≠ K.tail d₀)
    (hh : K.tail (K.reverse d) ≠ K.tail d₀) : ∃ r, PeelKeeps hd hreg hprop hk r d := by
  rcases peelTakes_cover hd hreg hprop hk (K.face d) with h | ⟨r, hr⟩
  · rcases peelTakes_cover hd hreg hprop hk (K.face (K.reverse d)) with h' | ⟨r, hr⟩
    · by_cases ho : K.face d = none
      · have hf := outer_reverse_ne hb d ho
        have hhr : K.tail (K.reverse (K.reverse d)) ≠ K.tail d₀ := by rwa [K.reverse_involutive]
        obtain ⟨i, hi, e⟩ := exists_down_of_pivot_face hreg hd hk hf h' hh hhr
        obtain ⟨r, hr⟩ := peelKeeps_down hd hreg hprop hk hi
        exact ⟨r, peelKeeps_reverse_iff hd hreg hprop hk |>.mp (e ▸ hr)⟩
      · obtain ⟨i, hi, rfl⟩ := exists_down_of_pivot_face hreg hd hk ho h ht hh
        exact peelKeeps_down hd hreg hprop hk hi
    · exact ⟨r, Or.inr (Or.inl hr)⟩
  · exact ⟨r, Or.inl hr⟩

namespace PeelBand.Region

variable {a b : ℕ × ℕ} (R : PeelBand.Region K d₀ a b) (B : K.PeelBand d₀ a b)

include B in
theorem fence_tail_iff {v : V} :
    v ∈ Set.range (K.tail ∘ R.fence.dart) ↔
      (∃ j, a.2 + 1 ≤ j ∧ j ≤ b.2 + 1 ∧ K.tail ((K.next^[j]) d₀) = v) ∨
      (∃ i, a.1 < i ∧ i < b.1 ∧ K.linkVertex d₀ i = v) := by
  have ha := B.link_lt
  have hb := B.link_le
  have hc := B.old_lt
  constructor
  · rintro ⟨t, ht⟩
    change K.tail (R.fence.dart t) = v at ht
    have htl := t.isLt
    unfold PeelBand.length at htl
    by_cases ho : t.val < b.2 - a.2
    · rw [R.old_dart t ho] at ht
      exact Or.inl ⟨a.2 + 1 + t.val, by omega, by omega, ht⟩
    · rw [R.link_dart t (by omega)] at ht
      by_cases hfirst : t.val = b.2 - a.2
      · rw [hfirst, Nat.sub_self, Nat.add_zero] at ht
        exact Or.inl ⟨b.2 + 1, by omega, le_rfl, B.right_eq.symm.trans ht⟩
      · let i := b.1 - (t.val - (b.2 - a.2))
        have he : K.linkLen d₀ - i = K.linkLen d₀ - b.1 + (t.val - (b.2 - a.2)) := by
          dsimp [i]
          omega
        exact Or.inr ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, by
          rw [linkVertex, he]
          exact ht⟩
  · rintro (⟨j, hj₁, hj₂, rfl⟩ | ⟨i, hi₁, hi₂, rfl⟩)
    · by_cases hj : j = b.2 + 1
      · subst j
        let t : Fin (PeelBand.length a b) := ⟨b.2 - a.2, by unfold PeelBand.length; omega⟩
        refine ⟨t, ?_⟩
        change K.tail (R.fence.dart t) = _
        rw [R.link_dart t le_rfl]
        simp only [t, Nat.sub_self, Nat.add_zero]
        exact B.right_eq
      · let t : Fin (PeelBand.length a b) := ⟨j - (a.2 + 1), by unfold PeelBand.length; omega⟩
        refine ⟨t, ?_⟩
        change K.tail (R.fence.dart t) = _
        rw [R.old_dart t (by dsimp [t]; omega), show a.2 + 1 + t.val = j by dsimp [t]; omega]
    · let t : Fin (PeelBand.length a b) := ⟨b.2 - a.2 + (b.1 - i), by unfold PeelBand.length; omega⟩
      refine ⟨t, ?_⟩
      change K.tail (R.fence.dart t) = _
      rw [R.link_dart t (by dsimp [t]; omega)]
      change K.dvert d₀ _ = K.dvert d₀ (K.linkLen d₀ - i)
      congr 1
      dsimp [t]
      omega

theorem not_keeps_off_fence_of_exceptional {d : D}
    (hf : K.PeelExceptional d₀ (K.face d)) (hv : R.side.keepsVertex (K.tail d)) :
    K.tail d ∈ Set.range (K.tail ∘ R.fence.dart) := by
  by_contra hoff
  rcases R.side.keeps_of_off_fence d hv hoff with ht | ⟨i, hi⟩
  · exact R.avoids_exceptional hf ht
  · exact hoff ⟨i, congrArg K.tail hi⟩

theorem onBoundary_disk_iff (hlen : 3 ≤ PeelBand.length a b) (v : R.side.Verts) :
    (R.side.disk hlen).OnBoundary v ↔ v.val ∈ Set.range (K.tail ∘ R.fence.dart) := by
  constructor
  · rintro ⟨d, hv, hf⟩
    obtain ⟨i, hi⟩ := (R.side.face_none_iff d).mp hf
    exact ⟨i, congrArg K.tail hi |>.trans (congrArg Subtype.val hv)⟩
  · rintro ⟨i, hi⟩
    exact ⟨R.side.fenceDart i, Subtype.ext hi, (R.side.face_none_iff _).mpr ⟨i, rfl⟩⟩

end PeelBand.Region

/-- Interior vertices of the parent that survive as interior vertices. -/
def DeepInterior (K : Disk V D F) (d₀ : D) (v : V) : Prop :=
  ¬ K.OnBoundary v ∧ ∀ i ≤ K.linkLen d₀, K.dvert d₀ i ≠ v

theorem deepInterior_iff_child (r : Fin (K.peelCount d₀)) (hs : ¬ BandSingle hd r)
    (v : (peelRegion hd hreg hprop hk r hs).side.Verts) :
    let R := peelRegion hd hreg hprop hk r hs
    let hlen := (band_spec hreg hprop hd hk r).length_ge_three hs
    ¬ (R.side.disk hlen).OnBoundary v ↔ K.DeepInterior d₀ v.val := by
  let R := peelRegion hd hreg hprop hk r hs
  let B := band_spec hreg hprop hd hk r
  let hlen := B.length_ge_three hs
  change ¬ (R.side.disk hlen).OnBoundary v ↔ K.DeepInterior d₀ v.val
  rw [R.onBoundary_disk_iff hlen]
  constructor
  · intro hoff
    refine ⟨fun ho => R.side.not_keepsVertex_of_onBoundary R.outer ho v.property hoff, ?_⟩
    intro i hi he
    rcases lt_or_eq_of_le hi with hi' | rfl
    · have hv : R.side.keepsVertex (K.tail (K.down d₀ i)) := by
        change R.side.keepsVertex (K.dvert d₀ i)
        rw [he]
        exact v.property
      have hmem := R.not_keeps_off_fence_of_exceptional (exceptional_face_down hreg hd hk hi') hv
      change K.dvert d₀ i ∈ _ at hmem
      rw [he] at hmem
      exact hoff hmem
    · have hv := K.dvert_last hreg hd hk
      rw [he] at hv
      exact R.side.not_keepsVertex_of_onBoundary R.outer
        ⟨_, hv.symm, (K.face_iterate ..).trans hd⟩ v.property hoff
  · rintro ⟨hv, hlink⟩ hf
    rcases (R.fence_tail_iff B).mp hf with ⟨j, _, _, he⟩ | ⟨i, _, hi, he⟩
    · exact hv ⟨_, he, (K.face_iterate ..).trans hd⟩
    · exact hlink (K.linkLen d₀ - i) (Nat.sub_le ..) he

theorem deepInterior_exists_region (hb : 3 ≤ K.boundaryLength) {v : V} (hv : K.DeepInterior d₀ v) :
    ∃ (r : Fin (K.peelCount d₀)) (hs : ¬ BandSingle hd r), (peelRegion hd hreg hprop hk r hs).side.keepsVertex v := by
  obtain ⟨d, hdv⟩ := K.tail_surjective v
  have htail : K.tail d ≠ K.tail d₀ := by
    intro he
    exact hv.1 ⟨d₀, he.symm.trans hdv, hd⟩
  have hhead : K.tail (K.reverse d) ≠ K.tail d₀ := by
    intro he
    have hex := exceptional_of_head_pivot he
    have hout : K.face d ≠ none := fun ho => hv.1 ⟨d, hdv, ho⟩
    obtain ⟨i, hi, hvi⟩ := pivot_face_vertex_on_link hreg hd hk hout hex htail
    exact hv.2 i hi (hvi.trans hdv)
  obtain ⟨r, hr⟩ := peelKeeps_cover hd hreg hprop hk hb htail hhead
  have hs : ¬ BandSingle hd r := by
    intro hs
    rcases hr with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, he⟩
    · exact hn hs
    · exact hn hs
    · have ho : K.face (singleDart hd r) = none := (K.face_iterate ..).trans hd
      rcases he with h | h
      · exact hv.1 ⟨d, hdv, h.symm ▸ ho⟩
      · have hout := onBoundary_head_of_outer ho
        rw [← h, K.reverse_involutive, hdv] at hout
        exact hv.1 hout
  exact ⟨r, hs, d, (peelKeeps_iff_side hd hreg hprop hk hs).mp hr, hdv⟩

theorem deepInterior_unique_region {v : V} (hv : K.DeepInterior d₀ v)
    {r s : Fin (K.peelCount d₀)} {hr : ¬ BandSingle hd r} {hs : ¬ BandSingle hd s}
    (hvr : (peelRegion hd hreg hprop hk r hr).side.keepsVertex v)
    (hvs : (peelRegion hd hreg hprop hk s hs).side.keepsVertex v) : r = s := by
  obtain ⟨d, hdv⟩ := K.tail_surjective v
  have closure {r : Fin (K.peelCount d₀)} {hn : ¬ BandSingle hd r}
      (hkeep : (peelRegion hd hreg hprop hk r hn).side.keepsVertex v) :
      PeelKeeps hd hreg hprop hk r d := by
    let T := peelRegion hd hreg hprop hk r hn
    apply (peelKeeps_iff_side hd hreg hprop hk hn).mpr
    apply T.side.keeps_of_off_fence d (hdv ▸ hkeep)
    intro hf
    have hvf := (deepInterior_iff_child hd hreg hprop hk r hn ⟨v, hkeep⟩).mpr hv
    exact hvf ((T.onBoundary_disk_iff _ _).mpr (hdv ▸ hf))
  exact peelKeeps_unique hd hreg hprop hk (closure hvr) (closure hvs)

end Pentagulation.LowerBridge.Disk
