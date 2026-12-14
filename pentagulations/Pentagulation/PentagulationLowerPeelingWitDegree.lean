import Pentagulation.PentagulationLowerPeelingWitVertices

/-!
# Degrees in the peeling regions

Every dart at a nonpivot vertex whose head is also different from the pivot
contributes to exactly one region's degree at that vertex.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

def PeelsAt (r : Fin (K.peelCount d₀)) (v : V) : Prop :=
  ∃ d, PeelKeeps hd hreg hprop hk r d ∧ K.tail d = v

noncomputable def peelDartsAt (r : Fin (K.peelCount d₀)) (v : V) : Finset D :=
  (K.dartsAt v).filter (PeelKeeps hd hreg hprop hk r)

noncomputable def peelDegree (r : Fin (K.peelCount d₀)) (v : V) : ℕ :=
  (peelDartsAt hd hreg hprop hk r v).card

theorem peelDegree_pos_iff {r : Fin (K.peelCount d₀)} {v : V} :
    0 < peelDegree hd hreg hprop hk r v ↔ PeelsAt hd hreg hprop hk r v := by
  simp only [peelDegree, peelDartsAt, PeelsAt, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, K.mem_dartsAt, and_comm]

theorem degree_after_pivot {v : V} :
    ((K.dartsAt v).filter fun d => K.tail (K.reverse d) ≠ K.tail d₀).card =
      K.degree v - if K.Radial d₀ v then 1 else 0 := by
  classical
  let pred : D → Prop := fun d => K.tail (K.reverse d) = K.tail d₀
  let S := (K.dartsAt v).filter pred
  have hle : S.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    exact K.unique_dart (Prod.ext
      (((K.mem_dartsAt ..).mp hx).trans ((K.mem_dartsAt ..).mp hy).symm) (hx'.trans hy'.symm))
  have hp : 0 < S.card ↔ K.Radial d₀ v := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨d, h⟩
      obtain ⟨ht, hh⟩ := Finset.mem_filter.mp h
      exact ⟨K.reverse d, hh, (congrArg K.tail (K.reverse_involutive d)).trans ((K.mem_dartsAt ..).mp ht)⟩
    · rintro ⟨d, ht, hh⟩
      exact ⟨K.reverse d, Finset.mem_filter.mpr ⟨(K.mem_dartsAt ..).mpr hh,
        (congrArg K.tail (K.reverse_involutive d)).trans ht⟩⟩
  have hcard : S.card = if K.Radial d₀ v then 1 else 0 := by
    by_cases hr : K.Radial d₀ v
    · rw [ite_eq_left hr]
      exact Nat.le_antisymm hle (hp.mpr hr)
    · rw [ite_eq_right hr]
      exact Nat.eq_zero_of_not_pos (mt hp.mp hr)
  have hadd := Finset.card_filter_add_card_filter_not (s := K.dartsAt v) pred
  change S.card + _ = (K.dartsAt v).card at hadd
  rw [hcard, K.card_dartsAt] at hadd
  change (if K.Radial d₀ v then 1 else 0) +
    ((K.dartsAt v).filter fun d => K.tail (K.reverse d) ≠ K.tail d₀).card = K.degree v at hadd
  omega

theorem peelDegree_sum (hb : 3 ≤ K.boundaryLength) {v : V}
    (hv : v ≠ K.tail d₀) (s : Finset (Fin (K.peelCount d₀)))
    (h : ∀ r, PeelsAt hd hreg hprop hk r v → r ∈ s) :
    (∑ r ∈ s, peelDegree hd hreg hprop hk r v) =
      K.degree v - if K.Radial d₀ v then 1 else 0 := by
  classical
  let S := (K.dartsAt v).filter fun d => K.tail (K.reverse d) ≠ K.tail d₀
  let bands := fun r => peelDartsAt hd hreg hprop hk r v
  have he : s.biUnion bands = S := by
    ext d
    constructor
    · intro hdmem
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hdmem
      obtain ⟨ht, hh⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨ht, peelKeeps_off_pivot hd hreg hprop hk
        ((peelKeeps_reverse_iff hd hreg hprop hk).mpr hh)⟩
    · intro hdmem
      obtain ⟨ht, hh⟩ := Finset.mem_filter.mp hdmem
      have ht' := (K.mem_dartsAt ..).mp ht
      obtain ⟨r, hr⟩ := peelKeeps_cover hd hreg hprop hk hb (ht'.trans_ne hv) hh
      exact Finset.mem_biUnion.mpr ⟨r, h r ⟨d, hr, ht'⟩, Finset.mem_filter.mpr ⟨ht, hr⟩⟩
  have hdisj : (s : Set _).PairwiseDisjoint bands := by
    intro r _ t _ hrt
    refine Finset.disjoint_left.mpr fun d hr ht => hrt ?_
    exact peelKeeps_unique hd hreg hprop hk (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp ht).2
  rw [← degree_after_pivot (d₀ := d₀)]
  change ∑ r ∈ s, (bands r).card = S.card
  rw [← Finset.card_biUnion hdisj, he]

/-- The closed interval of old indices and the open interval of new link
indices that make up a band boundary. -/
def BandBoundary (a b : ℕ × ℕ) (v : V) : Prop :=
  (∃ j, a.2 + 1 ≤ j ∧ j ≤ b.2 + 1 ∧ K.tail ((K.next^[j]) d₀) = v) ∨
    (∃ i, a.1 < i ∧ i < b.1 ∧ K.linkVertex d₀ i = v)

theorem peelsAt_iff_boundary {r : Fin (K.peelCount d₀)} {v : V}
    (hv : K.OnBoundary v ∨ ∃ i ≤ K.linkLen d₀, K.dvert d₀ i = v) :
    PeelsAt hd hreg hprop hk r v ↔ BandBoundary (K := K) (d₀ := d₀)
      (bandLeft hd r) (bandRight hd r) v := by
  let a := bandLeft hd r
  let b := bandRight hd r
  let B := band_spec hreg hprop hd hk r
  change PeelsAt hd hreg hprop hk r v ↔ BandBoundary (K := K) (d₀ := d₀) a b v
  by_cases hs : BandSingle hd r
  · have hs₁ : b.1 = a.1 + 1 := hs.1
    have hs₂ : b.2 = a.2 + 1 := hs.2
    have hl : K.tail (singleDart hd r) = K.tail ((K.next^[a.2 + 1]) d₀) := rfl
    have hr : K.tail (K.reverse (singleDart hd r)) = K.tail ((K.next^[b.2 + 1]) d₀) := by
      rw [singleDart, ← K.facial_step, ← Function.iterate_succ_apply' K.next (a.2 + 1) d₀,
        show (a.2 + 1).succ = b.2 + 1 by omega]
    constructor
    · rintro ⟨d, (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, he | he⟩), htail⟩
      · exact (hn hs).elim
      · exact (hn hs).elim
      · exact Or.inl ⟨a.2+1, le_rfl, by omega, hl.symm.trans (he ▸ htail)⟩
      · have hh := congrArg (K.tail ∘ K.reverse) he
        change K.tail (K.reverse (K.reverse d)) = K.tail (K.reverse (singleDart hd r)) at hh
        rw [K.reverse_involutive, hr] at hh
        exact Or.inl ⟨b.2+1, by omega, le_rfl, hh.symm.trans htail⟩
    · rintro (⟨j, hj₁, hj₂, hj⟩ | ⟨i, hi₁, hi₂, _⟩)
      · rcases lt_or_eq_of_le hj₂ with hj' | rfl
        · have he : j = a.2 + 1 := by omega
          subst j
          exact ⟨singleDart hd r, Or.inr (Or.inr ⟨hs, Or.inl rfl⟩), hl.trans hj⟩
        · exact ⟨K.reverse (singleDart hd r), Or.inr (Or.inr ⟨hs, Or.inr (K.reverse_involutive _)⟩), hr.trans hj⟩
      · omega
  · let R := peelRegion hd hreg hprop hk r hs
    unfold BandBoundary
    rw [← R.fence_tail_iff B]
    constructor
    · rintro ⟨d, hkeep, htail⟩
      have hkv : R.side.keepsVertex v :=
        ⟨d, (peelKeeps_iff_side hd hreg hprop hk hs).mp hkeep, htail⟩
      rcases hv with hv | ⟨i, hi, he⟩
      · by_contra hoff
        exact R.side.not_keepsVertex_of_onBoundary R.outer hv hkv hoff
      · rcases lt_or_eq_of_le hi with hi' | rfl
        · have hh : R.side.keepsVertex (K.tail (K.down d₀ i)) := by
            change R.side.keepsVertex (K.dvert d₀ i)
            rw [he]
            exact hkv
          have hf := R.not_keeps_off_fence_of_exceptional (exceptional_face_down hreg hd hk hi') hh
          change K.dvert d₀ i ∈ _ at hf
          rwa [he] at hf
        · have hv := (K.dvert_last hreg hd hk).symm.trans he
          by_contra hoff
          exact R.side.not_keepsVertex_of_onBoundary R.outer
            ⟨_, hv, (K.face_iterate ..).trans hd⟩ hkv hoff
    · rintro ⟨i, hi⟩
      exact ⟨R.fence.dart i, (peelKeeps_iff_side hd hreg hprop hk hs).mpr (Or.inr ⟨i, rfl⟩), hi⟩

end Pentagulation.LowerBridge.Disk
