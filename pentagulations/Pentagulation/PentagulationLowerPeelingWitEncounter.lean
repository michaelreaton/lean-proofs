import Pentagulation.PentagulationLowerPeelingWitEncoding

/-!
# Boundary encounters of the peeling link

The encounter list stores the search position and the index in the old rim
after dropping the pivot. In both coordinates the indices strictly increase.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval selections VertexCode.tagged from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

theorem linkVertex_zero (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.linkVertex d₀ 0 = K.tail ((K.next^[1]) d₀) := by
  simpa only [linkVertex, Nat.sub_zero] using K.dvert_last hreg hd hk

theorem linkVertex_last (hd : K.face d₀ = none) :
    K.linkVertex d₀ (K.linkLen d₀) = K.tail ((K.next^[K.boundaryLength - 1]) d₀) := by
  simpa only [linkVertex, Nat.sub_self] using K.dvert_zero hd

/-- An internal link position that reuses a vertex of the parent rim. -/
noncomputable def fanShared (K : Disk V D F) (d₀ : D) : List ℕ :=
  (interval 1 (K.linkLen d₀)).filter fun i => decide (K.OnBoundary (K.linkVertex d₀ i))

theorem mem_fanShared {i : ℕ} :
    i ∈ K.fanShared d₀ ↔ 1 ≤ i ∧ i < K.linkLen d₀ ∧ K.OnBoundary (K.linkVertex d₀ i) := by
  simp [fanShared, mem_interval, and_assoc]

/-- Match an encounter to its position in the old rim without the pivot. -/
noncomputable def oldIndex (K : Disk V D F) (d₀ : D) (hd : K.face d₀ = none) (i : ℕ) : ℕ :=
  if h : K.OnBoundary (K.linkVertex d₀ i) then
    ((K.boundaryIndex d₀ hd).symm ⟨_, (K.mem_boundaryVertices _).mpr h⟩).val - 1
  else 0

theorem oldIndex_spec (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i : ℕ} (hi : i ∈ K.fanShared d₀) :
    1 ≤ K.oldIndex d₀ hd i ∧ K.oldIndex d₀ hd i + 2 < K.boundaryLength ∧
      K.linkVertex d₀ i = K.tail ((K.next^[K.oldIndex d₀ hd i + 1]) d₀) := by
  obtain ⟨hi₁, hi₂, hob⟩ := mem_fanShared.mp hi
  let c := (K.boundaryIndex d₀ hd).symm ⟨_, (K.mem_boundaryVertices _).mpr hob⟩
  have hc : K.tail ((K.next^[c.val]) d₀) = K.linkVertex d₀ i :=
    (K.boundaryIndex_val d₀ hd c).symm.trans
      (congrArg Subtype.val ((K.boundaryIndex d₀ hd).apply_symm_apply _))
  have hc₀ : c.val ≠ 0 := by
    intro h
    rw [h, Function.iterate_zero_apply] at hc
    exact K.dvert_ne_pivot hreg hd hk (Nat.sub_le ..) hc.symm
  have hc₁ : c.val ≠ 1 := by
    intro h
    rw [h, ← K.linkVertex_zero hreg hd hk] at hc
    have := K.linkVertex_inj hreg hprop hd hk (Nat.zero_le _) hi₂.le hc
    omega
  have hc₂ : c.val ≠ K.boundaryLength - 1 := by
    intro h
    rw [h, ← K.linkVertex_last hd] at hc
    have := K.linkVertex_inj hreg hprop hd hk le_rfl hi₂.le hc
    omega
  have hval : K.oldIndex d₀ hd i = c.val - 1 := by
    unfold oldIndex
    rw [dite_eq_left hob]
  have hlt := c.isLt
  refine ⟨by omega, by omega, ?_⟩
  rw [show K.oldIndex d₀ hd i + 1 = c.val by omega]
  exact hc.symm

noncomputable def fanOldShared (K : Disk V D F) (d₀ : D) (hd : K.face d₀ = none) : List ℕ :=
  (K.fanShared d₀).map (K.oldIndex d₀ hd)

/-- All encounter pairs, including the two ends of the link. -/
noncomputable def encounters (K : Disk V D F) (d₀ : D) (hd : K.face d₀ = none) : List (ℕ × ℕ) :=
  (0, 0) :: (K.fanShared d₀).map (fun i => (i, K.oldIndex d₀ hd i)) ++
    [(K.linkLen d₀, K.boundaryLength - 2)]

@[simp] theorem encounters_length (hd : K.face d₀ = none) :
    (K.encounters d₀ hd).length = (K.fanShared d₀).length + 2 := by
  simp [encounters]

theorem zip_map_left_id {α β : Type*} (f : α → β) (xs : List α) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs <;> simp_all

theorem encounters_eq_joints (tag : V → Bool) (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.encounters d₀ hd =
      joints (K.peelProfile tag d₀) (K.fanSpent d₀) (K.fanShared d₀) (K.fanOldShared d₀ hd) := by
  unfold encounters joints fanOldShared
  rw [zip_map_left_id, slots_fanSpent tag hreg hd hk, List.length_tail, peelProfile_rim_length]
  rw [Nat.sub_sub, show 1 + 1 = 2 by rfl]

theorem encounter_mem_spec (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {z : ℕ × ℕ} (hz : z ∈ K.encounters d₀ hd) :
    z.1 ≤ K.linkLen d₀ ∧ z.2 + 1 < K.boundaryLength ∧
      K.linkVertex d₀ z.1 = K.tail ((K.next^[z.2 + 1]) d₀) := by
  simp only [encounters, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hz
  rcases hz with (rfl | ⟨i, hi, rfl⟩) | rfl
  · exact ⟨Nat.zero_le _, by have := K.boundaryLength_ge_two; omega, K.linkVertex_zero hreg hd hk⟩
  · have hs := oldIndex_spec hreg hprop hd hk hi
    have hi' := mem_fanShared.mp hi
    exact ⟨hi'.2.1.le, by omega, hs.2.2⟩
  · have hb := K.boundaryLength_ge_two
    have he : K.boundaryLength - 2 + 1 = K.boundaryLength - 1 := by omega
    exact ⟨le_rfl, by omega, by rw [he, K.linkVertex_last hd]⟩

theorem exists_mem_encounters (hd : K.face d₀ = none) {i : ℕ} (hi : i ≤ K.linkLen d₀)
    (hv : K.OnBoundary (K.linkVertex d₀ i)) :
    ∃ z ∈ K.encounters d₀ hd, z.1 = i := by
  by_cases hi₀ : i = 0
  · exact ⟨(0, 0), by simp [encounters], hi₀.symm⟩
  by_cases hiM : i = K.linkLen d₀
  · exact ⟨(K.linkLen d₀, K.boundaryLength - 2), by simp [encounters], hiM.symm⟩
  exact ⟨(i, K.oldIndex d₀ hd i), by simp [encounters, mem_fanShared, hv]; omega, rfl⟩

theorem encounters_pairwise_link (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    (K.encounters d₀ hd).Pairwise (fun a b => a.1 < b.1) := by
  have hM := K.linkLen_pos hreg hd hk
  have hp := (interval_pairwise 1 (K.linkLen d₀)).sublist
    (List.filter_sublist (p := fun i => decide (K.OnBoundary (K.linkVertex d₀ i))))
  unfold encounters
  rw [List.pairwise_append]
  refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr hp⟩, by simp, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact (mem_fanShared.mp hi).1
  · intro a ha b hb
    have he : b = (K.linkLen d₀, K.boundaryLength - 2) := List.mem_singleton.mp hb
    subst b
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hM
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact (mem_fanShared.mp hi).2.1

theorem encounter_consecutive (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {r : ℕ} (hr : r + 1 < (K.encounters d₀ hd).length) :
    let a := (K.encounters d₀ hd)[r]!
    let b := (K.encounters d₀ hd)[r + 1]!
    a.1 < b.1 ∧ a.2 < b.2 ∧
      ∀ i, a.1 < i → i < b.1 → ¬ K.OnBoundary (K.linkVertex d₀ i) := by
  let J := K.encounters d₀ hd
  change r + 1 < J.length at hr
  have hr₀ : r < J.length := by omega
  let a := J[r]
  let b := J[r + 1]
  change J[r]!.1 < J[r + 1]!.1 ∧ J[r]!.2 < J[r + 1]!.2 ∧ _
  rw [getElem!_pos J r hr₀, getElem!_pos J (r+1) hr]
  change a.1 < b.1 ∧ a.2 < b.2 ∧
    ∀ i, a.1 < i → i < b.1 → ¬ K.OnBoundary (K.linkVertex d₀ i)
  have hp := encounters_pairwise_link hreg hd hk
  have hab : a.1 < b.1 := hp.rel_getElem_of_lt hr₀ hr (by omega)
  have ha := encounter_mem_spec hreg hprop hd hk (List.getElem_mem (l := J) hr₀)
  have hb := encounter_mem_spec hreg hprop hd hk (List.getElem_mem (l := J) hr)
  change a.1 ≤ _ ∧ a.2 + 1 < _ ∧ _ at ha
  change b.1 ≤ _ ∧ b.2 + 1 < _ ∧ _ at hb
  have hbetween : ∀ i, a.1 < i → i < b.1 → ¬ K.OnBoundary (K.linkVertex d₀ i) := by
    intro i hai hib hv
    obtain ⟨z, hz, hzi⟩ := exists_mem_encounters hd (by omega : i ≤ K.linkLen d₀) hv
    obtain ⟨s, hs, hzs⟩ := List.mem_iff_getElem.mp hz
    have hse : J[s].1 = i := (congrArg Prod.fst hzs).trans hzi
    rcases Nat.le_or_ge s r with hsr | hrs
    · have hle : J[s].1 ≤ a.1 := by
        rcases lt_or_eq_of_le hsr with hlt | rfl
        · exact (hp.rel_getElem_of_lt hs hr₀ hlt).le
        · exact le_rfl
      omega
    · by_cases hsr : s = r
      · subst s
        exact (Nat.ne_of_lt hai) hse
      · have hle : b.1 ≤ J[s].1 := by
          rcases lt_or_eq_of_le (show r + 1 ≤ s by omega) with hlt | he
          · exact (hp.rel_getElem_of_lt hr hs hlt).le
          · subst s
            exact le_rfl
        omega
  refine ⟨hab, ?_, hbetween⟩
  let M := K.linkLen d₀
  have ho := K.encounter_order hreg hprop hd hk
    (i := M - b.1) (i' := M - a.1) (c := b.2 + 1) (c' := a.2 + 1)
    (by omega) (Nat.sub_le ..) (by omega) hb.2.1 (by omega) ha.2.1 hb.2.2 ha.2.2 (by
      intro m h₁ h₂
      have hm : K.linkLen d₀ - (M - m) = m := by change M - (M - m) = _; omega
      simpa only [linkVertex, hm] using hbetween (M - m) (by omega) (by omega))
  omega

private theorem pairwise_lt_of_adjacent {α : Type*} (f : α → ℕ) (xs : List α)
    (h : ∀ (i : ℕ) (hi : i + 1 < xs.length), f xs[i] < f xs[i + 1]) :
    xs.Pairwise (fun a b => f a < f b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i
      exact h j hj
    · exact (ih (by omega) (by omega)).trans (h j hj)

theorem encounters_pairwise_old (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    (K.encounters d₀ hd).Pairwise (fun a b => a.2 < b.2) := by
  apply pairwise_lt_of_adjacent
  intro i hi
  have h := (encounter_consecutive hreg hprop hd hk hi).2.1
  rwa [getElem!_pos _ i (by omega), getElem!_pos _ (i + 1) hi] at h

theorem sublist_of_lt_pairwise {xs ys : List ℕ} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (h : xs ⊆ ys) : xs.Sublist ys :=
  List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (hx.imp (fun h => h.ne)) h) hx hy

theorem fanOldShared_sublist (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    (K.fanOldShared d₀ hd).Sublist (interval 1 (K.boundaryLength - 2)) := by
  have h := encounters_pairwise_old hreg hprop hd hk
  simp only [encounters, List.pairwise_append, List.pairwise_cons] at h
  refine sublist_of_lt_pairwise ?_ (interval_pairwise ..) ?_
  · simpa only [fanOldShared, List.pairwise_map] using h.1.2
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have hs := oldIndex_spec hreg hprop hd hk hj
    exact mem_interval.mpr ⟨hs.1, by omega⟩

theorem fanOldShared_mem_selections (tag : V → Bool) (hreg : K.Regular) (hprop : K.Proper)
    (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.fanOldShared d₀ hd ∈ selections (interval 1 ((K.peelProfile tag d₀).rim.tail.length - 1))
      (K.fanShared d₀).length := by
  rw [List.length_tail, peelProfile_rim_length, Nat.sub_sub]
  have he : (K.fanOldShared d₀ hd).length = (K.fanShared d₀).length := List.length_map _
  rw [← he]
  exact mem_selections (fanOldShared_sublist hreg hprop hd hk)

end Pentagulation.LowerBridge.Disk
