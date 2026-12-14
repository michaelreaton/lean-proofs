import Pentagulation.PentagulationLowerPeelingWitDegree

/-!
# Child disks of a peeling fan
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

namespace Fence.Side

variable {k : ℕ} {C : K.Fence k} (S : C.Side) (hk : 3 ≤ k)

omit [DecidableEq F] in
theorem disk_degree_filter (v : S.Verts) :
    (S.disk hk).degree v = (Finset.univ.filter fun d => K.tail d = v.val ∧ S.keeps d).card := by
  unfold Disk.degree
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hd).2,
      d.property⟩
  · intro d hd
    obtain ⟨ht, hs⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨⟨d, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ht⟩, rfl⟩

omit [DecidableEq V] in
theorem disk_size_of_eq {f : S.Faces} {g : F} (hf : f.val = some g) :
    (S.disk hk).size f = K.size g := by
  unfold Disk.size
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((S.face_some_iff d f).mp (Finset.mem_filter.mp hd).2).trans hf⟩
  · intro d hd
    have h := (Finset.mem_filter.mp hd).2.trans hf.symm
    let e : S.Darts := ⟨d, Or.inl (h.symm ▸ f.property)⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_some_iff e f).mpr h⟩, rfl⟩

omit [DecidableEq V] [DecidableEq F] in
theorem disk_boundaryLength_eq : (S.disk hk).boundaryLength = k := by
  refine Eq.trans (b := (Finset.univ : Finset (Fin k)).card) ?_ ?_
  swap
  · simp
  unfold Disk.boundaryLength
  symm
  refine Finset.card_nbij S.fenceDart ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.face_none_iff _).mpr ⟨i, rfl⟩⟩
  · intro i _ j _ he
    exact C.dart_injective (congrArg Subtype.val he)
  · intro d hd
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp (Finset.mem_filter.mp hd).2
    exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩

omit [DecidableEq V] [DecidableEq F] in
theorem disk_outer_iterate {i : ℕ} (hi : i < k) :
    (((S.disk hk).next)^[i]) (S.fenceDart ⟨0, by omega⟩) = S.fenceDart ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    change S.next (S.fenceDart ⟨i, _⟩) = _
    rw [S.next_fence]
    congr 1
    rcases k with _ | k
    · omega
    · apply Fin.ext
      apply coe_finRotate_of_ne_last
      intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_last] at h
      omega

omit [DecidableEq V] [DecidableEq F] in
theorem disk_face_none_of_parent {d : S.Darts} (houter : ¬ S.takes none)
    (hd : K.face d.val = none) : (S.disk hk).face d = none := by
  change S.face d = none
  unfold Fence.Side.face
  rw [hd, dite_eq_right houter]

end Fence.Side

variable (hd : K.face d₀ = none) (hreg : K.Regular) (hprop : K.Proper)
  (hk : 2 ≤ K.degree (K.tail d₀))

variable (r : Fin (K.peelCount d₀)) (hs : ¬ BandSingle hd r)

noncomputable abbrev childRegion := peelRegion hd hreg hprop hk r hs

include hreg hprop hk hs in
theorem childLength_ge_three : 3 ≤ PeelBand.length (bandLeft hd r) (bandRight hd r) :=
  (band_spec hreg hprop hd hk r).length_ge_three hs

noncomputable def peelChild :=
  (childRegion hd hreg hprop hk r hs).side.disk (childLength_ge_three hd hreg hprop hk r hs)

theorem peelChild_length :
    (peelChild hd hreg hprop hk r hs).boundaryLength = PeelBand.length (bandLeft hd r) (bandRight hd r) :=
  Fence.Side.disk_boundaryLength_eq _ _

noncomputable def peelChildStart : (childRegion hd hreg hprop hk r hs).side.Darts :=
  (childRegion hd hreg hprop hk r hs).side.fenceDart
    ⟨0, by have := childLength_ge_three hd hreg hprop hk r hs; omega⟩

theorem peelChild_outer :
    (peelChild hd hreg hprop hk r hs).face (peelChildStart hd hreg hprop hk r hs) = none :=
  (Fence.Side.face_none_iff _ _).mpr ⟨_, rfl⟩

theorem peelChild_degree (v : (childRegion hd hreg hprop hk r hs).side.Verts) :
    (peelChild hd hreg hprop hk r hs).degree v = peelDegree hd hreg hprop hk r v.val := by
  unfold peelChild peelDegree peelDartsAt
  rw [Fence.Side.disk_degree_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, K.mem_dartsAt,
    peelKeeps_iff_side hd hreg hprop hk hs]

theorem peelChild_regular : (peelChild hd hreg hprop hk r hs).Regular := by
  let R := childRegion hd hreg hprop hk r hs
  let N := childLength_ge_three hd hreg hprop hk r hs
  constructor
  · intro v hv
    have hf := mt (R.onBoundary_disk_iff N v).mpr hv
    have hdeg := R.side.disk_degree_filter N v
    have he : (Finset.univ.filter fun d => K.tail d = v.val ∧ R.side.keeps d) =
        K.dartsAt v.val := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, K.mem_dartsAt]
      exact ⟨And.left, fun ht => ⟨ht, R.side.keeps_of_off_fence d (ht ▸ v.property) (ht ▸ hf)⟩⟩
    rw [peelChild, hdeg, he, K.card_dartsAt]
    exact hreg.1 _ ((deepInterior_iff_child hd hreg hprop hk r hs v).mp hv).1
  · intro f
    obtain ⟨g, hfg⟩ := Option.ne_none_iff_exists'.mp (fun h => R.outer (h ▸ f.property))
    rw [peelChild, R.side.disk_size_of_eq N hfg]
    exact hreg.2 g

theorem peelChild_proper : (peelChild hd hreg hprop hk r hs).Proper :=
  (childRegion hd hreg hprop hk r hs).side.disk_proper _ hprop
    (childRegion hd hreg hprop hk r hs).outer

noncomputable def peelChildTag (tag : V → Bool)
    (v : (childRegion hd hreg hprop hk r hs).side.Verts) : Bool :=
  tag v.val && decide (K.OnBoundary v.val)

theorem peelChild_tagSafe (tag : V → Bool) (htag : K.TagSafe tag) :
    (peelChild hd hreg hprop hk r hs).TagSafe (peelChildTag hd hreg hprop hk r hs tag) := by
  intro d ht hh
  obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hh, _⟩ := Bool.and_eq_true_iff.mp hh
  let R := childRegion hd hreg hprop hk r hs
  exact (htag d.val ht hh).imp
    (R.side.disk_face_none_of_parent _ R.outer) (R.side.disk_face_none_of_parent _ R.outer)

theorem peelChild_card_lt :
    Fintype.card (childRegion hd hreg hprop hk r hs).side.Verts < Fintype.card V := by
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  intro h
  obtain ⟨v, he⟩ := h (K.tail d₀)
  obtain ⟨d, hd', hdv⟩ := v.property
  exact peelKeeps_off_pivot hd hreg hprop hk ((peelKeeps_iff_side hd hreg hprop hk hs).mpr hd')
    (hdv.trans he)

end Pentagulation.LowerBridge.Disk
