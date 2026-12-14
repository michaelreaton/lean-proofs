import Pentagulation.PentagulationLowerPeelingWitEncounter
import Pentagulation.PentagulationLowerPeelingWitFanFaces

/-!
# The regions between successive link encounters

Each consecutive pair bounds either a single old edge or a side of the cut
whose oriented fence follows the old arc and returns on the link.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

/-- Consecutive old vertices on the link, in the order of the search. -/
structure PeelBand (K : Disk V D F) (d₀ : D) (a b : ℕ × ℕ) : Prop where
  link_lt : a.1 < b.1
  old_lt : a.2 < b.2
  link_le : b.1 ≤ K.linkLen d₀
  old_bound : b.2 + 1 < K.boundaryLength
  left_eq : K.linkVertex d₀ a.1 = K.tail ((K.next^[a.2 + 1]) d₀)
  right_eq : K.linkVertex d₀ b.1 = K.tail ((K.next^[b.2 + 1]) d₀)
  between : ∀ i, a.1 < i → i < b.1 → ¬ K.OnBoundary (K.linkVertex d₀ i)

theorem peelBand_encounters (hreg : K.Regular) (hprop : K.Proper) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {r : ℕ} (hr : r + 1 < (K.encounters d₀ hd).length) :
    K.PeelBand d₀ (K.encounters d₀ hd)[r]! (K.encounters d₀ hd)[r + 1]! := by
  let J := K.encounters d₀ hd
  change r + 1 < J.length at hr
  obtain ⟨hlt, hlt', hmid⟩ := encounter_consecutive hreg hprop hd hk hr
  have hl : J[r]! ∈ J := by
    rw [getElem!_pos J r (by omega)]
    exact List.getElem_mem _
  have hh : J[r + 1]! ∈ J := by
    rw [getElem!_pos J (r+1) hr]
    exact List.getElem_mem _
  exact ⟨hlt, hlt', (encounter_mem_spec hreg hprop hd hk hh).1,
    (encounter_mem_spec hreg hprop hd hk hh).2.1,
    (encounter_mem_spec hreg hprop hd hk hl).2.2,
    (encounter_mem_spec hreg hprop hd hk hh).2.2, hmid⟩

namespace PeelBand

variable {a b : ℕ × ℕ}

def Single (a b : ℕ × ℕ) : Prop := b.1 = a.1 + 1 ∧ b.2 = a.2 + 1

def length (a b : ℕ × ℕ) : ℕ := b.2 - a.2 + (b.1 - a.1)

theorem length_ge_three (B : K.PeelBand d₀ a b) (hs : ¬ Single a b) :
    3 ≤ length a b := by
  have h₁ := B.link_lt
  have h₂ := B.old_lt
  unfold length
  by_contra! h
  exact hs ⟨by omega, by omega⟩

theorem single_reverse_down (B : K.PeelBand d₀ a b) (hs : Single a b) :
    K.reverse (K.down d₀ (K.linkLen d₀ - b.1)) = (K.next^[a.2 + 1]) d₀ := by
  have h₁ := B.link_le
  have h₂ := hs.1
  have h₃ := hs.2
  apply K.unique_dart
  refine Prod.ext ?_ ?_
  · change K.tail (K.reverse (K.down d₀ (K.linkLen d₀ - b.1))) =
      K.tail ((K.next^[a.2+1]) d₀)
    rw [K.head_down, show K.linkLen d₀ - b.1 + 1 = K.linkLen d₀ - a.1 by omega]
    exact B.left_eq
  · change K.tail (K.reverse (K.reverse (K.down d₀ (K.linkLen d₀ - b.1)))) =
      K.tail (K.reverse ((K.next^[a.2+1]) d₀))
    rw [K.reverse_involutive, ← K.facial_step,
      ← Function.iterate_succ_apply' K.next (a.2 + 1) d₀, show (a.2 + 1).succ = b.2 + 1 by omega]
    exact B.right_eq

structure Region (K : Disk V D F) (d₀ : D) (a b : ℕ × ℕ) where
  fence : K.Fence (length a b)
  side : fence.Side
  outer : ¬ side.takes none
  old_dart : ∀ t, t.val < b.2 - a.2 → fence.dart t = (K.next^[a.2 + 1 + t.val]) d₀
  link_dart : ∀ t, b.2 - a.2 ≤ t.val →
    fence.dart t = K.down d₀ (K.linkLen d₀ - b.1 + (t.val - (b.2 - a.2)))
  avoids_fan : ∀ l, ¬ side.takes (K.face (K.spoke d₀ l))

theorem exists_region (B : K.PeelBand d₀ a b) (hreg : K.Regular) (hprop : K.Proper)
    (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) (hs : ¬ Single a b) :
    Nonempty (Region K d₀ a b) := by
  let M := K.linkLen d₀
  have h₁ := B.link_lt
  have h₂ := B.old_lt
  have h₃ : b.1 ≤ M := B.link_le
  have hex := K.exists_region hreg hprop hd hk
    (i := M - b.1) (i' := M - a.1) (c := b.2 + 1) (c' := a.2 + 1)
    (by omega) (Nat.sub_le ..) (by omega) (by omega) B.old_bound B.right_eq B.left_eq
    (by
      intro n hn hn'
      have hh : K.linkLen d₀ - (M - n) = n := by change M - (M - n) = _; omega
      simpa only [linkVertex, hh] using B.between (M - n) (by omega) (by omega))
    (fun ⟨h, h'⟩ => hs ⟨by omega, by omega⟩)
  have he₁ : b.2 + 1 - (a.2 + 1) = b.2 - a.2 := by omega
  have he₂ : M - a.1 - (M - b.1) = b.1 - a.1 := by omega
  rw [he₁, he₂] at hex
  obtain ⟨C, A, ho, hold, hlink, hfan, _⟩ := hex
  exact ⟨⟨C, A, ho, hold, hlink, hfan⟩⟩

namespace Region

variable {a' b' : ℕ × ℕ} (R : Region K d₀ a b)

theorem avoids_exceptional {f : Option F}
    (hf : K.PeelExceptional d₀ f) : ¬ R.side.takes f := by
  rcases hf with rfl | ⟨d, ht, rfl⟩
  · exact R.outer
  · obtain ⟨l, _, he⟩ := K.exists_turn_pow d₀ d ht
    change K.spoke d₀ l = d at he
    rw [← he]
    exact R.avoids_fan l

theorem fence_exceptional (B : K.PeelBand d₀ a b) (hreg : K.Regular)
    (hd : K.face d₀ = none) (hk : 2 ≤ K.degree (K.tail d₀)) (t : Fin (length a b)) :
    K.PeelExceptional d₀ (K.face (R.fence.dart t)) := by
  by_cases ht : t.val < b.2 - a.2
  · rw [R.old_dart t ht]
    exact Or.inl ((K.face_iterate ..).trans hd)
  · rw [R.link_dart t (by omega)]
    have hs := t.isLt
    have h₁ := B.link_lt
    have h₂ := B.link_le
    unfold length at hs
    exact exceptional_face_down hreg hd hk (by omega)

theorem takes_reverse_old (_B : K.PeelBand d₀ a b) {i : ℕ}
    (h₁ : a.2 + 1 ≤ i) (h₂ : i < b.2 + 1) :
    R.side.takes (K.face (K.reverse ((K.next^[i]) d₀))) := by
  let t : Fin (length a b) := ⟨i - (a.2+1), by unfold length; omega⟩
  have h := R.side.takes_backward t
  rwa [R.old_dart t (by dsimp [t]; omega), show a.2 + 1 + t.val = i by dsimp [t]; omega] at h

theorem takes_reverse_link (B : K.PeelBand d₀ a b) {i : ℕ}
    (h₁ : K.linkLen d₀ - b.1 ≤ i) (h₂ : i < K.linkLen d₀ - a.1) :
    R.side.takes (K.face (K.reverse (K.down d₀ i))) := by
  have h₃ := B.link_le
  let t : Fin (length a b) := ⟨b.2 - a.2 + (i - (K.linkLen d₀ - b.1)), by unfold length; omega⟩
  have h := R.side.takes_backward t
  rwa [R.link_dart t (by dsimp [t]; omega),
    show K.linkLen d₀ - b.1 + (t.val - (b.2 - a.2)) = i by dsimp [t]; omega] at h

end Region
end PeelBand

end Pentagulation.LowerBridge.Disk
