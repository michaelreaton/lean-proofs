import Pentagulation.PentagulationLowerPeelingWitLink

/-!
# Faces of the pivot fan

The link darts are precisely the darts of the bounded pivot faces whose
endpoints both differ from the pivot.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq F] {K : Disk V D F} {d₀ : D}

theorem down_eq_next_pow (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {l j : ℕ}
    (hl₁ : 1 ≤ l) (hl : l < K.degree (K.tail d₀)) (hj₁ : 1 ≤ j) (hj : j + 2 ≤ K.psize d₀ l) :
    let i := K.above d₀ l + (j - 1)
    i < K.linkLen d₀ ∧ K.down d₀ i = (K.next ^ j) (K.spoke d₀ l) := by
  let i := K.above d₀ l + (j - 1)
  have hpred := K.above_pred d₀ hl₁ hl
  have hle : K.above d₀ (l - 1) ≤ K.linkLen d₀ := K.above_anti (Nat.zero_le _)
  have hi : i < K.linkLen d₀ := by dsimp [i]; omega
  obtain ⟨m, hm₁, hm, hlow, hhigh, he⟩ := K.down_spec hreg hd hk i hi
  have hml : m = l := by
    rcases lt_trichotomy m l with h | h | h
    · have hanti := K.above_anti (d₀ := d₀) (l := m) (m := l - 1) (by omega)
      dsimp [i] at hlow
      omega
    · exact h
    · have hanti := K.above_anti (d₀ := d₀) (l := l) (m := m - 1) (by omega)
      have hpred' := K.above_pred d₀ hm₁ hm
      dsimp [i] at hhigh
      omega
  subst m
  refine ⟨hi, ?_⟩
  rw [he, show i - K.above d₀ l + 1 = j by dsimp [i]; omega]

/-- Exceptional faces of the peeling partition: the outer face and all bounded
faces incident to the pivot. -/
def PeelExceptional (K : Disk V D F) (d₀ : D) (f : Option F) : Prop :=
  f = none ∨ ∃ d, K.tail d = K.tail d₀ ∧ K.face d = f

theorem exceptional_face_down (hreg : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {i : ℕ} (hi : i < K.linkLen d₀) :
    K.PeelExceptional d₀ (K.face (K.down d₀ i)) := by
  obtain ⟨l, _, _, hf⟩ := K.face_down hreg hd hk hi
  exact Or.inr ⟨K.spoke d₀ l, K.tail_spoke d₀ l, hf.symm⟩

omit [DecidableEq V] [DecidableEq F] in
theorem exceptional_of_tail_pivot {d : D} (ht : K.tail d = K.tail d₀) :
    K.PeelExceptional d₀ (K.face d) := Or.inr ⟨d, ht, rfl⟩

omit [DecidableEq V] [DecidableEq F] in
theorem exceptional_of_head_pivot {d : D} (ht : K.tail (K.reverse d) = K.tail d₀) :
    K.PeelExceptional d₀ (K.face d) :=
  Or.inr ⟨K.next d, (K.facial_step d).trans ht, K.face_next d⟩

theorem dart_pivot_face_spec (hd : K.face d₀ = none) {d : D}
    (hn : K.face d ≠ none) (hf : K.PeelExceptional d₀ (K.face d)) :
    ∃ l j, 1 ≤ l ∧ l < K.degree (K.tail d₀) ∧ j < K.psize d₀ l ∧
      d = (K.next ^ j) (K.spoke d₀ l) := by
  obtain ⟨e, htail, hface⟩ := hf.resolve_left hn
  obtain ⟨l, hl, he⟩ := K.exists_turn_pow d₀ e htail
  change K.spoke d₀ l = e at he
  have hl₁ : 1 ≤ l := by
    by_contra! h
    have hz : l = 0 := by omega
    subst l
    exact hn (hface ▸ (he ▸ hd))
  rw [← he] at hface
  let Q := K.faceDarts (K.face (K.spoke d₀ l))
  obtain ⟨j, hj, hpow⟩ := (K.face_isCycleOn _).exists_pow_eq
    ((K.mem_faceDarts ..).mpr rfl) ((K.mem_faceDarts ..).mpr hface.symm)
  exact ⟨l, j, hl₁, hl, hj, hpow.symm⟩

theorem exists_down_of_pivot_face (hr : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {d : D}
    (hn : K.face d ≠ none) (hf : K.PeelExceptional d₀ (K.face d))
    (ht : K.tail d ≠ K.tail d₀) (hh : K.tail (K.reverse d) ≠ K.tail d₀) :
    ∃ i < K.linkLen d₀, d = K.down d₀ i := by
  obtain ⟨l, j, hl₁, hl, hj, rfl⟩ := dart_pivot_face_spec hd hn hf
  have hj₁ : 1 ≤ j := by
    by_contra! h
    have hz : j = 0 := by omega
    subst j
    exact ht (K.tail_spoke ..)
  have hj₂ : j + 2 ≤ K.psize d₀ l := by
    by_contra! h
    have he : j = K.psize d₀ l - 1 := by omega
    have hprev := K.next_pow_spoke_pred (d₀ := d₀) (l - 1)
    rw [Nat.sub_add_cancel hl₁] at hprev
    rw [he, psize, hprev, K.reverse_involutive] at hh
    exact hh (K.tail_spoke ..)
  exact ⟨_, (down_eq_next_pow hr hd hk hl₁ hl hj₁ hj₂).1,
    (down_eq_next_pow hr hd hk hl₁ hl hj₁ hj₂).2.symm⟩

theorem pivot_face_vertex_on_link (hr : K.Regular) (hd : K.face d₀ = none)
    (hk : 2 ≤ K.degree (K.tail d₀)) {d : D} (hn : K.face d ≠ none)
    (hf : K.PeelExceptional d₀ (K.face d)) (ht : K.tail d ≠ K.tail d₀) :
    ∃ i ≤ K.linkLen d₀, K.dvert d₀ i = K.tail d := by
  by_cases hh : K.tail (K.reverse d) = K.tail d₀
  · obtain ⟨l, hl, he⟩ := K.exists_turn_pow d₀ (K.reverse d) hh
    change K.spoke d₀ l = K.reverse d at he
    exact ⟨K.above d₀ l, K.above_anti (Nat.zero_le l),
      by rw [dvert_above hr hd hk hl, he, K.reverse_involutive]⟩
  · obtain ⟨i, hi, rfl⟩ := exists_down_of_pivot_face hr hd hk hn hf ht hh
    exact ⟨i, hi.le, rfl⟩

end Pentagulation.LowerBridge.Disk
