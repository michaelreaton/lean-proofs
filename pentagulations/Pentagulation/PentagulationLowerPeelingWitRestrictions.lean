import Pentagulation.PentagulationLowerPeelingWitEncounter

/-!
# Search restrictions on a peeling fan

The tag condition rules out both a radial chord to a tagged pivot and a link
chord between two tagged encounters. The reuse bounds count the old and new
vertices of the link separately.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval selections VertexCode.tagged from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

theorem tagged_degree_code (q : ℕ) (t : Bool) :
    VertexCode.tagged (2 * q + if t then 1 else 0) = t := by
  cases t <;> simp [VertexCode.tagged]

theorem tagged_peelProfile_head (tag : V → Bool) :
    VertexCode.tagged (K.peelProfile tag d₀).rim.head! = tag (K.tail d₀) := by
  rw [List.head!_eq_getElem!, peelProfile_rim_get tag (by have := K.boundaryLength_ge_two; omega)]
  exact tagged_degree_code _ _

theorem tagged_peelProfile_tail (tag : V → Bool) {i : ℕ} (hi : i + 1 < K.boundaryLength) :
    VertexCode.tagged (K.peelProfile tag d₀).rim.tail[i]! = tag (K.tail ((K.next^[i+1]) d₀)) := by
  rw [peelProfile_tail_get tag hi]
  exact tagged_degree_code _ _

theorem radial_tags_incompatible (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {tag : V → Bool} (htag : K.TagSafe tag) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < K.linkLen d₀) (hr : K.Radial d₀ (K.linkVertex d₀ i))
    (hp : tag (K.tail d₀) = true) (hv : tag (K.linkVertex d₀ i) = true) : False := by
  obtain ⟨l, hl, he⟩ := (linkVertex_radial_iff hreg hprop hd hk hi₂.le).mp hr
  have hl₀ : 0 < l := by
    by_contra! h
    have hz : l = 0 := by omega
    rw [hz, ← linkLen, Nat.sub_self] at he
    omega
  have hlt : l + 1 < K.degree (K.tail d₀) := by
    by_contra! h
    have htop : l = K.degree (K.tail d₀) - 1 := by omega
    rw [htop, above_top, Nat.sub_zero] at he
    omega
  have hx : K.linkVertex d₀ i = K.tail (K.reverse (K.spoke d₀ l)) := by
    unfold linkVertex
    have h := K.above_anti (d₀ := d₀) (l := 0) (Nat.zero_le l)
    change K.above d₀ l ≤ K.linkLen d₀ at h
    rw [show K.linkLen d₀ - i = K.above d₀ l by omega, dvert_above hreg hd hk hl]
  have h := spoke_off_outer hd hl₀ hlt
  exact (htag (K.spoke d₀ l) (by simpa only [K.tail_spoke] using hp) (hx ▸ hv)).elim h.1 h.2

private theorem shared_tag_test (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {tag : V → Bool} (htag : K.TagSafe tag) {i : ℕ}
    (hi : i ∈ K.fanShared d₀) :
    (VertexCode.tagged (K.peelProfile tag d₀).rim.head! && !(K.fanOmits d₀).contains i &&
      VertexCode.tagged (K.peelProfile tag d₀).rim.tail[K.oldIndex d₀ hd i]!) = false := by
  obtain ⟨hi₁, hi₂, _⟩ := mem_fanShared.mp hi
  have hs := oldIndex_spec hreg hprop hd hk hi
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true, Bool.not_eq_true', tagged_peelProfile_head,
    tagged_peelProfile_tail tag (by omega : K.oldIndex d₀ hd i + 1 < K.boundaryLength), ← hs.2.2] at h
  obtain ⟨⟨hp, hm⟩, hv⟩ := h
  have hr : K.Radial d₀ (K.linkVertex d₀ i) := by
    by_contra hn
    have hmem := mem_fanOmits.mpr ⟨hi₁, hi₂, hn⟩
    have hcontains := List.contains_iff_mem.mpr hmem
    simp_all
  exact radial_tags_incompatible hreg hprop hd hk htag hi₁ hi₂ hr hp hv

theorem fanShared_no_tag (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {tag : V → Bool} (htag : K.TagSafe tag) :
    ((K.fanShared d₀).zip (K.fanOldShared d₀ hd)).any
      (fun x => VertexCode.tagged (K.peelProfile tag d₀).rim.head! &&
        !(K.fanOmits d₀).contains x.1 && VertexCode.tagged (K.peelProfile tag d₀).rim.tail[x.2]!) =
      false := by
  rw [fanOldShared, zip_map_left_id, List.any_eq_false]
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  exact Bool.eq_false_iff.mp (shared_tag_test hreg hprop hd hk htag hi)

theorem fanShared_sublist_permitted (hreg : K.Regular) (hprop : K.Proper)
    (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) {tag : V → Bool}
    (htag : K.TagSafe tag) :
    (K.fanShared d₀).Sublist (permitted (K.peelProfile tag d₀) (K.fanSpent d₀) (K.fanOmits d₀)) := by
  rw [permitted, slots_fanSpent tag hreg hd hk]
  apply sublist_of_lt_pairwise
  · exact (interval_pairwise 1 _).sublist List.filter_sublist
  · exact (interval_pairwise 1 _).sublist List.filter_sublist
  · intro i hi
    obtain ⟨hi₁, hi₂, _⟩ := mem_fanShared.mp hi
    refine List.mem_filter.mpr ⟨mem_interval.mpr ⟨hi₁, hi₂⟩, ?_⟩
    have htest := shared_tag_test hreg hprop hd hk htag hi
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨hp, hall⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.eq_false_iff.mp htest
    refine Bool.and_eq_true_iff.mpr ⟨hp, List.all_eq_true.mp hall _ ?_⟩
    have hs := oldIndex_spec hreg hprop hd hk hi
    have hlen := K.peelProfile_rim_length (d₀ := d₀) tag
    have hj : K.oldIndex d₀ hd i < (K.peelProfile tag d₀).rim.tail.length := by
      rw [List.length_tail, hlen]
      omega
    rw [getElem!_pos (K.peelProfile tag d₀).rim.tail (K.oldIndex d₀ hd i) hj]
    exact List.getElem_mem hj

private theorem noBad_of_adjacent (old : List ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ (r : ℕ), r + 1 < xs.length → badPair old xs[r]! xs[r + 1]! = false) :
    NoBad old xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys =>
      refine ⟨h 0 (by simp), ih ?_⟩
      intro r hr
      simpa only [List.getElem!_cons_succ, Nat.add_assoc] using
        h (r + 1) (by simp only [List.length_cons] at hr ⊢; omega)

theorem encounters_no_bad (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {tag : V → Bool} (htag : K.TagSafe tag) :
    NoBad (K.peelProfile tag d₀).rim.tail (K.encounters d₀ hd) := by
  apply noBad_of_adjacent
  intro r hr
  let J := K.encounters d₀ hd
  change r + 1 < J.length at hr
  let a := J[r]!
  let b := J[r+1]!
  have ha : a ∈ J := by
    dsimp only [a]
    rw [getElem!_pos J r (by omega)]
    exact List.getElem_mem _
  have hb : b ∈ J := by
    dsimp only [b]
    rw [getElem!_pos J (r+1) hr]
    exact List.getElem_mem _
  obtain ⟨haM, haB, haV⟩ := encounter_mem_spec hreg hprop hd hk ha
  obtain ⟨hbM, hbB, hbV⟩ := encounter_mem_spec hreg hprop hd hk hb
  change badPair _ a b = false
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [badPair, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, tagged_peelProfile_tail tag haB,
    tagged_peelProfile_tail tag hbB, ← haV, ← hbV] at h
  obtain ⟨⟨⟨hlink, hne⟩, hat⟩, hbt⟩ := h
  let n := K.linkLen d₀ - b.1
  have hn : n < K.linkLen d₀ := by dsimp [n]; omega
  have hn₁ : n + 1 = K.linkLen d₀ - a.1 := by dsimp [n]; omega
  have hhead : K.tail (K.reverse (K.down d₀ n)) = K.linkVertex d₀ a.1 := by
    rw [K.head_down, hn₁]
    rfl
  have hout := (htag (K.down d₀ n) hbt (hhead ▸ hat)).resolve_left
    (K.face_down_ne_none hreg hd hk hn)
  have he : K.reverse (K.down d₀ n) = (K.next^[a.2+1]) d₀ :=
    K.face_simple _ _ (hout.trans ((K.face_iterate ..).trans hd).symm) (hhead.trans haV)
  have hnext : K.tail ((K.next^[a.2 + 1 + 1]) d₀) = K.tail ((K.next^[b.2 + 1]) d₀) := by
    rw [Function.iterate_succ_apply', K.facial_step, ← he, K.reverse_involutive, ← hbV]
    rfl
  have hcon := (encounter_consecutive hreg hprop hd hk hr).2.1
  change a.2 < b.2 at hcon
  have hidx : a.2 + 1 + 1 < K.boundaryLength := by omega
  have h := congrArg Fin.val (K.boundary_tail_inj d₀ hd
    (a₁ := ⟨_, hidx⟩) (a₂ := ⟨_, hbB⟩) hnext)
  simp only at h
  exact hne (by omega)

theorem fanShared_reused_ge (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) (tag : V → Bool) :
    slots (K.peelProfile tag d₀) (K.fanSpent d₀) - (K.peelProfile tag d₀).inside ≤
      (K.fanShared d₀).length := by
  classical
  let S := Finset.Ico 1 (K.linkLen d₀)
  have he : (K.fanShared d₀).toFinset =
      S.filter (K.OnBoundary ∘ K.linkVertex d₀) := by
    ext i
    simp [S, mem_fanShared, and_assoc]
  have hn : (K.fanShared d₀).Nodup :=
    ((interval_pairwise 1 _).sublist List.filter_sublist).imp (fun h => h.ne)
  have hc := Finset.card_filter_add_card_filter_not (s := S) (K.OnBoundary ∘ K.linkVertex d₀)
  rw [← he, List.toFinset_card_of_nodup hn] at hc
  have hle : (S.filter fun i => ¬ (K.OnBoundary ∘ K.linkVertex d₀) i).card ≤
      K.interiorVertices.card := by
    apply Finset.card_le_card_of_injOn (K.linkVertex d₀)
    · intro i hi
      exact (K.mem_interiorVertices _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact K.linkVertex_inj hreg hprop hd hk
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.le
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2.le hij
  have hin := K.inside_profile tag d₀ hd hreg
  change (K.peelProfile tag d₀).inside = _ at hin
  have hsize := slots_fanSpent tag hreg hd hk
  have hS : S.card = K.linkLen d₀ - 1 := Nat.card_Ico _ _
  omega

end Pentagulation.LowerBridge.Disk
