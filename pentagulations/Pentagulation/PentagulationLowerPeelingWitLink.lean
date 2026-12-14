import Pentagulation.PentagulationLowerPeelingRegion

/-!
# Endpoints and radial positions of the peeling link

The fan traverses the link from the predecessor of the pivot to its successor.
A vertex of the link is adjacent to the pivot exactly at a transition between
pivot faces or at one of the two ends.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

omit [DecidableEq V] in
/-- The two outward darts of the outer cycle at its starting vertex. -/
theorem outer_darts_distinct (hd : K.face d₀ = none) (hb : 3 ≤ K.boundaryLength) :
    d₀ ≠ K.reverse ((K.next^[K.boundaryLength - 1]) d₀) := by
  intro he
  have ht : K.tail ((K.next^[1]) d₀) = K.tail ((K.next^[K.boundaryLength - 1]) d₀) := by
    rw [Function.iterate_one, K.facial_step]
    exact (congrArg (K.tail ∘ K.reverse) he).trans
      (congrArg K.tail (K.reverse_involutive _))
  have hi := K.boundary_tail_inj d₀ hd (a₁ := ⟨1, by omega⟩)
    (a₂ := ⟨K.boundaryLength - 1, by omega⟩) ht
  have := congrArg Fin.val hi
  simp only at this
  omega

theorem degree_ge_two_of_outer (hd : K.face d₀ = none) (hb : 3 ≤ K.boundaryLength) :
    2 ≤ K.degree (K.tail d₀) := by
  have hp : K.tail (K.reverse ((K.next^[K.boundaryLength - 1]) d₀)) = K.tail d₀ := by
    rw [K.reverse_prevOuter hd, K.tail_spoke]
  exact Finset.one_lt_card.mpr
    ⟨d₀, (K.mem_dartsAt ..).mpr rfl, _, (K.mem_dartsAt ..).mpr hp, outer_darts_distinct hd hb⟩

/-- The first vertex on the fan's traversal is the predecessor of the pivot. -/
theorem dvert_zero (hd : K.face d₀ = none) :
    K.dvert d₀ 0 = K.tail ((K.next^[K.boundaryLength - 1]) d₀) := by
  change K.tail (K.next (K.spoke d₀ (K.degree (K.tail d₀) - 1))) = _
  rw [← K.reverse_prevOuter hd, K.facial_step, K.reverse_involutive]

/-- The last vertex on the fan's traversal is the successor of the pivot. -/
theorem dvert_last (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.dvert d₀ (K.linkLen d₀) = K.tail ((K.next^[1]) d₀) := by
  rw [K.dvert_linkLen hreg hd hk, ← K.head_spoke (d₀ := d₀) 0, Function.iterate_one, K.facial_step]
  rfl

theorem above_strictAnti (hreg : K.Regular) (hd : K.face d₀ = none)
    {l m : ℕ} (hlm : l < m) (hm : m < K.degree (K.tail d₀)) :
    K.above d₀ m < K.above d₀ l := by
  have h₁ := K.above_pred d₀ (l := m) (by omega) hm
  have h₂ := K.above_anti (d₀ := d₀) (l := l) (m := m - 1) (by omega)
  have h₃ := K.psize_ge hreg (l := m) (by omega) hm hd
  omega

/-- At the beginning of each face's link arc we meet the head of its spoke. -/
theorem dvert_above (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {l : ℕ} (hl : l < K.degree (K.tail d₀)) :
    K.dvert d₀ (K.above d₀ l) = K.tail (K.reverse (K.spoke d₀ l)) := by
  by_cases hzero : l = 0
  · subst l
    exact (K.dvert_last hreg hd hk).trans (K.facial_step d₀)
  have hlt : K.above d₀ l < K.linkLen d₀ := above_strictAnti hreg hd (by omega) hl
  obtain ⟨m, hm₀, hm, hlow, hhigh, hdart⟩ := K.down_spec hreg hd hk _ hlt
  have he : m = l := by
    rcases lt_trichotomy m l with h | h | h
    · exact (not_le_of_gt (above_strictAnti hreg hd h hl) hlow).elim
    · exact h
    · have h₁ := K.above_pred d₀ (l := m) hm₀ hm
      have h₂ := K.above_anti (d₀ := d₀) (l := l) (m := m - 1) (by omega)
      omega
  subst m
  unfold dvert
  rw [hdart, Nat.sub_self, Nat.zero_add, pow_one, K.facial_step]

/-- Outgoing darts other than the two outer edges have no outer face on either side. -/
theorem spoke_off_outer (hd : K.face d₀ = none) {l : ℕ} (hl₀ : 0 < l)
    (hl : l + 1 < K.degree (K.tail d₀)) :
    K.face (K.spoke d₀ l) ≠ none ∧ K.face (K.reverse (K.spoke d₀ l)) ≠ none :=
  ⟨K.spoke_face_ne_none hd hl₀ (by omega),
    (K.face_reverse_spoke l).symm ▸ K.spoke_face_ne_none hd (by omega) hl⟩

/-- A link position is radial exactly when it is indexed by a spoke. -/
theorem dvert_radial_iff (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i : ℕ} (hi : i ≤ K.linkLen d₀) :
    (∃ d, K.tail d = K.tail d₀ ∧ K.tail (K.reverse d) = K.dvert d₀ i) ↔
      ∃ l < K.degree (K.tail d₀), i = K.above d₀ l := by
  constructor
  · rintro ⟨d, ht, hh⟩
    obtain ⟨l, hl, he⟩ := K.exists_turn_pow d₀ d ht
    change K.spoke d₀ l = d at he
    refine ⟨l, hl, K.dvert_inj hreg hprop hd hk hi (K.above_anti (Nat.zero_le l)) ?_⟩
    rw [dvert_above hreg hd hk hl, he, hh]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨K.spoke d₀ l, K.tail_spoke d₀ l, (dvert_above hreg hd hk hl).symm⟩

/-- The surplus spent by the fan is the sum of the surpluses of its pivot faces. -/
def fanSpent (K : Disk V D F) (d₀ : D) : ℕ :=
  ∑ l ∈ Finset.Ico 1 (K.degree (K.tail d₀)), (K.psize d₀ l - 3)

theorem linkLen_eq (hreg : K.Regular) (hd : K.face d₀ = none)
    (_hk : 2 ≤ K.degree (K.tail d₀)) :
    K.linkLen d₀ = K.degree (K.tail d₀) - 1 + K.fanSpent d₀ := by
  have hterm (l : ℕ) (hl : l ∈ Finset.Ico 1 (K.degree (K.tail d₀))) :
      K.psize d₀ l - 2 = 1 + (K.psize d₀ l - 3) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hl
    have := K.psize_ge hreg (l := l) (by omega) h₂ hd
    omega
  unfold linkLen above fanSpent
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]
  simp

/-- The bounded faces incident to a pivot. -/
noncomputable def pivotFaces (K : Disk V D F) (d₀ : D) : Finset F :=
  Finset.univ.filter fun f => ∃ d, K.tail d = K.tail d₀ ∧ K.face d = some f

@[simp] theorem mem_pivotFaces {f : F} :
    f ∈ K.pivotFaces d₀ ↔ ∃ d, K.tail d = K.tail d₀ ∧ K.face d = some f := by
  simp [pivotFaces]

theorem fanSpent_eq (hd : K.face d₀ = none) :
    K.fanSpent d₀ = ∑ f ∈ K.pivotFaces d₀, (K.size f - 3) := by
  classical
  let faceOf (l : ℕ) (hl : l ∈ Finset.Ico 1 (K.degree (K.tail d₀))) : F :=
    (K.face (K.spoke d₀ l)).get (by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hl
      exact Option.isSome_iff_ne_none.mpr (K.spoke_face_ne_none hd (by omega) h₂))
  have hface (l : ℕ) (hl : l ∈ Finset.Ico 1 (K.degree (K.tail d₀))) :
      K.face (K.spoke d₀ l) = some (faceOf l hl) := (Option.some_get _).symm
  unfold fanSpent
  apply Finset.sum_bij faceOf
  · intro l hl
    exact mem_pivotFaces.mpr ⟨K.spoke d₀ l, K.tail_spoke d₀ l, hface l hl⟩
  · intro l hl m hm he
    apply K.spoke_face_inj (Finset.mem_Ico.mp hl).2 (Finset.mem_Ico.mp hm).2
    rw [hface l hl, hface m hm, he]
  · intro f hf
    obtain ⟨d, ht, hfd⟩ := mem_pivotFaces.mp hf
    obtain ⟨l, hl, he⟩ := K.exists_turn_pow d₀ d ht
    change K.spoke d₀ l = d at he
    have h₀ : 1 ≤ l := by
      by_contra! hn
      have hz : l = 0 := by omega
      subst l
      have hstart : d₀ = d := he
      rw [← hstart, hd] at hfd
      contradiction
    let hm := Finset.mem_Ico.mpr ⟨h₀, hl⟩
    exact ⟨l, hm, Option.some.inj ((hface l hm).symm.trans (he ▸ hfd))⟩
  · intro l hl
    rw [psize, hface l hl]
    rfl

theorem fanSpent_le_surplus (hd : K.face d₀ = none) : K.fanSpent d₀ ≤ K.surplus := by
  rw [fanSpent_eq hd, surplus]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Pentagulation.LowerBridge.Disk
