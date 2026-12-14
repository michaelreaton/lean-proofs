import Pentagulation.PentagulationLowerPeelingWitLink
import Pentagulation.PentagulationLowerPeelingWitness

/-!
# Fan data for the peeling search

Search positions run from the successor of the pivot to its predecessor.
The list of omitted spokes is therefore indexed by the reversed link.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open LowerProfiles LowerProfiles.PeelingSearch
open private interval selections VertexCode.tagged from Pentagulation.PentagulationLowerProfiles

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

def linkVertex (K : Disk V D F) (d₀ : D) (j : ℕ) : V :=
  K.dvert d₀ (K.linkLen d₀ - j)

theorem linkVertex_inj (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i j : ℕ} (hi : i ≤ K.linkLen d₀)
    (hj : j ≤ K.linkLen d₀) (he : K.linkVertex d₀ i = K.linkVertex d₀ j) : i = j := by
  have h := K.dvert_inj hreg hprop hd hk (Nat.sub_le ..) (Nat.sub_le ..) he
  omega

def Radial (K : Disk V D F) (d₀ : D) (v : V) : Prop :=
  ∃ d, K.tail d = K.tail d₀ ∧ K.tail (K.reverse d) = v

theorem linkVertex_radial_iff (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i : ℕ} (hi : i ≤ K.linkLen d₀) :
    K.Radial d₀ (K.linkVertex d₀ i) ↔
      ∃ l < K.degree (K.tail d₀), i = K.linkLen d₀ - K.above d₀ l := by
  unfold Radial linkVertex
  rw [K.dvert_radial_iff hreg hprop hd hk (Nat.sub_le ..)]
  constructor <;> rintro ⟨l, hl, he⟩ <;> refine ⟨l, hl, ?_⟩
  · omega
  · have := K.above_anti (d₀ := d₀) (l := 0) (Nat.zero_le l)
    change K.above d₀ l ≤ K.linkLen d₀ at this
    omega

theorem radial_interior_positions (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    ((Finset.Ico 1 (K.linkLen d₀)).filter (K.Radial d₀ ∘ K.linkVertex d₀)).card =
      K.degree (K.tail d₀) - 2 := by
  classical
  let k := K.degree (K.tail d₀)
  let M := K.linkLen d₀
  have hcard : (Finset.Ico 1 (k - 1)).card =
      ((Finset.Ico 1 M).filter (K.Radial d₀ ∘ K.linkVertex d₀)).card := by
    apply Finset.card_nbij (fun l => M - K.above d₀ l)
    · intro l hl
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ico.mp hl
      have h₁ : K.above d₀ l < M := K.above_strictAnti hreg hd (by omega) (by omega)
      have h₂ : 0 < K.above d₀ l :=
        (K.above_top d₀) ▸ K.above_strictAnti hreg hd (by omega : l < k - 1) (by omega)
      change M - K.above d₀ l ∈ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        (linkVertex_radial_iff hreg hprop hd hk (i := M - K.above d₀ l) (by omega)).mpr ⟨l, by omega, rfl⟩⟩
    · intro l hl l' hl' he
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ico.mp hl
      obtain ⟨hl₁', hl₂'⟩ := Finset.mem_Ico.mp hl'
      have h₁ : K.above d₀ l ≤ M := K.above_anti (Nat.zero_le _)
      have h₂ : K.above d₀ l' ≤ M := K.above_anti (Nat.zero_le _)
      change M - K.above d₀ l = M - K.above d₀ l' at he
      rcases lt_trichotomy l l' with h | h | h
      · have := K.above_strictAnti hreg hd h (show l' < k by omega)
        omega
      · exact h
      · have := K.above_strictAnti hreg hd h (show l < k by omega)
        omega
    · intro i hi
      obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      obtain ⟨l, hl, he⟩ := (linkVertex_radial_iff hreg hprop hd hk hi₂.le).mp hr
      have hl₀ : l ≠ 0 := by
        rintro rfl
        change i = M - M at he
        omega
      have hlt : l < k - 1 := by
        by_contra! hn
        have h : l = k - 1 := by omega
        rw [h, K.above_top, Nat.sub_zero] at he
        omega
      exact ⟨l, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, he.symm⟩
  rw [← hcard, Nat.card_Ico]
  omega

/-- Search positions at which the link has a detour through a pivot face. -/
noncomputable def fanOmits (K : Disk V D F) (d₀ : D) : List ℕ :=
  (interval 1 (K.linkLen d₀)).filter fun i => decide (¬ K.Radial d₀ (K.linkVertex d₀ i))

theorem mem_fanOmits {i : ℕ} :
    i ∈ K.fanOmits d₀ ↔ 1 ≤ i ∧ i < K.linkLen d₀ ∧ ¬ K.Radial d₀ (K.linkVertex d₀ i) := by
  simp [fanOmits, mem_interval, and_assoc]

theorem interval_pairwise (a b : ℕ) : (interval a b).Pairwise (· < ·) := by
  unfold interval
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_left h _)

theorem length_fanOmits (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) : (K.fanOmits d₀).length = K.fanSpent d₀ := by
  classical
  have hn : (K.fanOmits d₀).Nodup :=
    ((interval_pairwise 1 _).sublist List.filter_sublist).imp (fun h => h.ne)
  have he : (K.fanOmits d₀).toFinset =
      (Finset.Ico 1 (K.linkLen d₀)).filter (fun i => ¬ K.Radial d₀ (K.linkVertex d₀ i)) := by
    ext i
    simp only [List.mem_toFinset, mem_fanOmits, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 (K.linkLen d₀))
    (K.Radial d₀ ∘ K.linkVertex d₀)
  have hcn : ((Finset.Ico 1 (K.linkLen d₀)).filter
      (fun i => ¬ (K.Radial d₀ ∘ K.linkVertex d₀) i)).card = (K.fanOmits d₀).length := by
    rw [← List.toFinset_card_of_nodup hn, he]
    rfl
  rw [radial_interior_positions hreg hprop hd hk, Nat.card_Ico, hcn,
    linkLen_eq hreg hd hk] at hc
  omega

def peelProfile (K : Disk V D F) (tag : V → Bool) (d₀ : D) : Profile :=
  ⟨K.boundaryWord tag d₀, K.surplus⟩

theorem peelProfile_rim_length (tag : V → Bool) :
    (K.peelProfile tag d₀).rim.length = K.boundaryLength := by
  simp [peelProfile, boundaryWord]

theorem peelProfile_rim_get (tag : V → Bool) {i : ℕ} (hi : i < K.boundaryLength) :
    (K.peelProfile tag d₀).rim[i]! =
      2 * K.degree (K.tail ((K.next^[i]) d₀)) + if tag (K.tail ((K.next^[i]) d₀)) then 1 else 0 := by
  have h : i < (K.peelProfile tag d₀).rim.length := by simpa [peelProfile_rim_length] using hi
  rw [getElem!_pos (K.peelProfile tag d₀).rim i h]
  simp [peelProfile, boundaryWord]

theorem peelProfile_tail_get (tag : V → Bool) {i : ℕ} (hi : i + 1 < K.boundaryLength) :
    (K.peelProfile tag d₀).rim.tail[i]! =
      2 * K.degree (K.tail ((K.next^[i+1]) d₀)) + if tag (K.tail ((K.next^[i+1]) d₀)) then 1 else 0 := by
  have h : i + 1 < (K.peelProfile tag d₀).rim.length := by simpa [peelProfile_rim_length] using hi
  rw [getElem!_pos (K.peelProfile tag d₀).rim.tail i (by rw [List.length_tail]; omega),
    List.getElem_tail, ← getElem!_pos (K.peelProfile tag d₀).rim (i + 1) h]
  exact peelProfile_rim_get tag hi

theorem slots_fanSpent (tag : V → Bool) (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) :
    slots (K.peelProfile tag d₀) (K.fanSpent d₀) + 1 = K.linkLen d₀ := by
  have he := peelProfile_rim_get (K := K) (d₀ := d₀) tag (i := 0)
    (by have := K.boundaryLength_ge_two; omega)
  rw [← List.head!_eq_getElem!] at he
  unfold slots
  rw [he, Function.iterate_zero_apply, linkLen_eq hreg hd hk]
  split <;> omega

theorem fanOmits_mem_selections (tag : V → Bool) (hreg : K.Regular) (hprop : K.Proper)
    (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) :
    K.fanOmits d₀ ∈ selections (interval 1 (slots (K.peelProfile tag d₀) (K.fanSpent d₀) + 1))
      (K.fanSpent d₀) := by
  rw [slots_fanSpent tag hreg hd hk, ← length_fanOmits hreg hprop hd hk]
  exact mem_selections List.filter_sublist

end Pentagulation.LowerBridge.Disk
