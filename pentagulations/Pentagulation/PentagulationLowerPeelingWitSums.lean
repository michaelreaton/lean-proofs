import Pentagulation.PentagulationLowerPeelingWitWord

/-!
# Additive counts for peeling
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}
variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

noncomputable def bandFaces (r : Fin (K.peelCount d₀)) : Finset F :=
  Finset.univ.filter fun f => PeelTakes hd hreg hprop hk r (some f)

theorem bandSpent_eq (r : Fin (K.peelCount d₀)) :
    bandSpent hd hreg hprop hk r = ∑ f ∈ bandFaces hd hreg hprop hk r, (K.size f - 3) := by
  classical
  by_cases hs : ¬ BandSingle hd r
  · let R := childRegion hd hreg hprop hk r hs
    rw [bandSpent, dite_eq_left hs, Disk.surplus]
    let g (f : R.side.Faces) := f.val.get (Option.isSome_iff_ne_none.mpr (fun hf => R.outer (hf ▸ f.property)))
    have hg (f : R.side.Faces) : f.val = some (g f) := (Option.some_get _).symm
    apply Finset.sum_nbij g
    · intro f _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hg f ▸ f.property⟩
    · intro f _ f' _ he
      exact Subtype.ext ((hg f).trans ((congrArg some he).trans (hg f').symm))
    · intro f h
      obtain ⟨hn, ht⟩ := (Finset.mem_filter.mp h).2
      let x : R.side.Faces := ⟨some f, ht⟩
      exact ⟨x, Finset.mem_univ _, Option.some.inj (hg x).symm⟩
    · intro f _
      rw [peelChild, R.side.disk_size_of_eq _ (hg f)]
  · rw [bandSpent, dite_eq_right hs]
    have he : bandFaces hd hreg hprop hk r = ∅ := by
      ext f
      exact iff_of_false (fun h => hs ((Finset.mem_filter.mp h).2).choose) (by simp)
    rw [he, Finset.sum_empty]

theorem band_budget_sum :
    (∑ r, bandSpent hd hreg hprop hk r) = K.surplus - K.fanSpent d₀ := by
  classical
  let S := bandFaces hd hreg hprop hk
  have hdisj : ((Finset.univ : Finset (Fin (K.peelCount d₀))) : Set _).PairwiseDisjoint S := by
    intro r _ s _ hne
    refine Finset.disjoint_left.mpr fun f hr hs => hne ?_
    exact peelTakes_unique hd hreg hprop hk (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
  have he : Finset.univ.biUnion S = (K.pivotFaces d₀)ᶜ := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · rintro ⟨r, h⟩ h'
      exact peelTakes_avoids hd hreg hprop hk (Or.inr (mem_pivotFaces.mp h')) (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨r, hr⟩ := (peelTakes_cover hd hreg hprop hk (some f)).resolve_left
        (fun he => he.elim (by simp) fun hp => h (mem_pivotFaces.mpr hp))
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  simp only [bandSpent_eq]
  change ∑ r, ∑ f ∈ S r, _ = _
  rw [← Finset.sum_biUnion hdisj, he, fanSpent_eq hd]
  have h := Finset.sum_add_sum_compl (K.pivotFaces d₀) (fun f => K.size f - 3)
  change _ + _ = K.surplus at h
  omega

noncomputable def bandInside (r : Fin (K.peelCount d₀)) : ℕ :=
  if hs : ¬ BandSingle hd r then (peelChild hd hreg hprop hk r hs).interiorVertices.card else 0

noncomputable def bandDeepVertices (r : Fin (K.peelCount d₀)) : Finset V :=
  Finset.univ.filter fun v => K.DeepInterior d₀ v ∧
    ∃ hs : ¬ BandSingle hd r, (childRegion hd hreg hprop hk r hs).side.keepsVertex v

theorem bandInside_eq (r : Fin (K.peelCount d₀)) :
    bandInside hd hreg hprop hk r = (bandDeepVertices hd hreg hprop hk r).card := by
  classical
  by_cases hs : ¬ BandSingle hd r
  · rw [bandInside, dite_eq_left hs]
    refine Finset.card_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (deepInterior_iff_child hd hreg hprop hk r hs v).mp
          ((Disk.mem_interiorVertices ..).mp hv), hs, v.property⟩
    · intro v hv
      obtain ⟨hdeep, hns, hkeep⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v, hkeep⟩, (Disk.mem_interiorVertices ..).mpr
        ((deepInterior_iff_child hd hreg hprop hk r hns _).mpr hdeep), rfl⟩
  · rw [bandInside, dite_eq_right hs]
    symm
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => hs ((Finset.mem_filter.mp hv).2.2.choose))

theorem band_inside_sum_deep (hb : 3 ≤ K.boundaryLength) :
    (∑ r, bandInside hd hreg hprop hk r) = (Finset.univ.filter (K.DeepInterior d₀)).card := by
  classical
  let T := bandDeepVertices hd hreg hprop hk
  have hdisj : ((Finset.univ : Finset (Fin (K.peelCount d₀))) : Set _).PairwiseDisjoint T := by
    intro r _ s _ hne
    refine Finset.disjoint_left.mpr fun v hr hs => hne ?_
    obtain ⟨hdeep, _, hr⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨_, _, hs⟩ := (Finset.mem_filter.mp hs).2
    exact deepInterior_unique_region hd hreg hprop hk hdeep hr hs
  have he : Finset.univ.biUnion T = Finset.univ.filter (K.DeepInterior d₀) := by
    ext v
    simp only [Finset.mem_biUnion, T, bandDeepVertices, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, h, _⟩ => h, ?_⟩
    intro h
    obtain ⟨r, hs, hk⟩ := deepInterior_exists_region hd hreg hprop hk hb h
    exact ⟨r, h, hs, hk⟩
  simp only [bandInside_eq]
  change ∑ r, (T r).card = _
  rw [← Finset.card_biUnion hdisj, he]

include hd hreg hprop hk in
theorem deepInterior_card (tag : V → Bool) :
    (Finset.univ.filter (K.DeepInterior d₀)).card =
      (K.peelProfile tag d₀).inside + (K.fanShared d₀).length -
        slots (K.peelProfile tag d₀) (K.fanSpent d₀) := by
  classical
  let L := Finset.Ico 1 (K.linkLen d₀)
  let Lnew := L.filter fun i => ¬ K.OnBoundary (K.linkVertex d₀ i)
  let P := fun v : V => ∀ i ≤ K.linkLen d₀, K.dvert d₀ i ≠ v
  let old := K.interiorVertices.filter fun v => ¬ P v
  have hl : Lnew.card + (K.fanShared d₀).length = K.linkLen d₀ - 1 := by
    have he : (K.fanShared d₀).toFinset = L.filter (fun i => K.OnBoundary (K.linkVertex d₀ i)) := by
      ext i
      simp [L, mem_fanShared, and_assoc]
    have hn : (K.fanShared d₀).Nodup :=
      ((interval_pairwise 1 _).sublist List.filter_sublist).imp (fun h => h.ne)
    rw [← List.toFinset_card_of_nodup hn, he, add_comm, ← Nat.card_Ico]
    exact Finset.card_filter_add_card_filter_not (s := L) (fun i => K.OnBoundary (K.linkVertex d₀ i))
  have hc : Lnew.card = old.card := by
    apply Finset.card_nbij (K.linkVertex d₀)
    · intro i hi
      obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(K.mem_interiorVertices _).mpr hn,
        fun h => h (K.linkLen d₀ - i) (Nat.sub_le ..) rfl⟩
    · intro i hi j hj he
      exact K.linkVertex_inj hreg hprop hd hk
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.le
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2.le he
    · intro v hv
      obtain ⟨hv, hex⟩ := Finset.mem_filter.mp hv
      change ¬ (∀ i ≤ K.linkLen d₀, K.dvert d₀ i ≠ v) at hex
      push Not at hex
      obtain ⟨i, hi, he⟩ := hex
      have hn := (K.mem_interiorVertices _).mp hv
      have hi₀ : 0 < i := by
        by_contra! h
        have hz : i = 0 := by omega
        subst i
        exact hn ⟨_, (K.dvert_zero hd).symm.trans he, (K.face_iterate ..).trans hd⟩
      have hiM : i < K.linkLen d₀ := by
        by_contra! h
        have hz : i = K.linkLen d₀ := by omega
        subst i
        exact hn ⟨_, (K.dvert_last hreg hd hk).symm.trans he, (K.face_iterate ..).trans hd⟩
      have hlink : K.linkVertex d₀ (K.linkLen d₀ - i) = v := by
        rw [linkVertex, Nat.sub_sub_self hi, he]
      exact ⟨K.linkLen d₀ - i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlink ▸ hn⟩, hlink⟩
  have he : (Finset.univ.filter (K.DeepInterior d₀)) = K.interiorVertices.filter P := by
    ext v
    simp [P, DeepInterior]
  rw [he]
  have hadd := Finset.card_filter_add_card_filter_not (s := K.interiorVertices) P
  change _ + old.card = _ at hadd
  have hin := K.inside_profile tag d₀ hd hreg
  change (K.peelProfile tag d₀).inside = _ at hin
  have hslots := slots_fanSpent tag hreg hd hk
  omega

theorem band_inside_sum (tag : V → Bool) (hb : 3 ≤ K.boundaryLength) :
    (∑ r, bandInside hd hreg hprop hk r) =
      (K.peelProfile tag d₀).inside + (K.fanShared d₀).length -
        slots (K.peelProfile tag d₀) (K.fanSpent d₀) := by
  rw [band_inside_sum_deep hd hreg hprop hk hb, deepInterior_card hd hreg hprop hk tag]

theorem childInside_eq_bandInside (tag : V → Bool) (hb : 3 ≤ K.boundaryLength)
    (r : Fin (K.peelCount d₀)) :
    childInside (bandMiddle hd tag r) (bandNew hd r) (bandLeftCode hd hreg hprop hk tag r)
      (bandEndCode hd hreg hprop hk tag r) (bandSpent hd hreg hprop hk r) =
      bandInside hd hreg hprop hk r := by
  by_cases hs : BandSingle hd r
  · simp [childInside, bandInside, hs, (band_single_iff hd hreg hprop hk tag r).mpr hs]
  · have hn : single (bandMiddle hd tag r) (bandNew hd r) ≠ true :=
      mt (band_single_iff hd hreg hprop hk tag r).mp hs
    rw [childInside, ite_eq_right hn, bandInside, dite_eq_left hs]
    rw [← (peelChild hd hreg hprop hk r hs).inside_profile _ _ (peelChild_outer hd hreg hprop hk r hs)
      (peelChild_regular hd hreg hprop hk r hs)]
    unfold Profile.inside Profile.verticesBeforeSubtraction
    rw [peelChild_word hd hreg hprop hk tag r hb hs]
    have hspent : bandSpent hd hreg hprop hk r = (peelChild hd hreg hprop hk r hs).surplus := by
      rw [bandSpent, dite_eq_left hs]
    rw [← hspent]
    rfl

end Pentagulation.LowerBridge.Disk
