import Watson.DelayMixed
import Watson.DelaySpectrum

/-!
# Prescribing the failure even with symmetry

Form a symmetric square matrix on vertex-edge pairs by requiring both
cross-incidences. Its kth power is the mixed product studied above.
-/

namespace Watson.Delay.Mixed
open Fintype
open scoped Classical

abbrev Point (V : Type) := Option V × Edge V
def square (V : Type) (x y : Point V) :=
  (graph V).inc x.1 y.2 ∧ (graph V).inc y.1 x.2

variable {V : Type}

lemma square_symm (k : ℕ) (x y : Fin k → Point V) :
    power (square V) k x y ↔ power (square V) k y x :=
  ⟨fun h i => (h i).symm,fun h i => (h i).symm⟩

lemma mixed_rank (V : Type) [Fintype V] (k : ℕ) :
    binaryRank (power (square V) k) = binaryRank (cross (V := V) (k := k)) := by
  let f (x : Fin k → Point V) : Node V k := (fun i => (x i).1,fun i => (x i).2)
  let g (x : Node V k) (i : Fin k) : Point V := (x.1 i,x.2 i)
  apply le_antisymm
  · exact pull f f (fun x y => ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩)
  · exact pull g g (fun x y => ⟨fun h i => ⟨h.1 i,h.2 i⟩,
      fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩)

lemma square_upper (V : Type) [Fintype V] (k : ℕ) :
    binaryRank (power (square V) k) ≤ binaryRank (power (graph V).inc k) ^ 2 := by
  rw [mixed_rank,pow_two]
  obtain ⟨ι,fi,R,C,hc,ho,hu⟩ := rank_attained (power (graph V).inc k)
  refine rank_le ⟨ι × ι,inferInstance,fun q x => R q.1 x.1 ∧ C q.2 x.2,
    fun q y => C q.1 y.2 ∧ R q.2 y.1,?_,?_,?_⟩
  · rw [card_prod]
    exact Nat.mul_le_mul hc hc
  · exact fun q x y hx hy => ⟨ho _ _ _ hx.1 hy.1,ho _ _ _ hy.2 hx.2⟩
  · intro x y h
    obtain ⟨i,⟨hr,hc⟩,hi⟩ := hu _ _ h.1
    obtain ⟨j,⟨hr',hc'⟩,hj⟩ := hu _ _ h.2
    exact ⟨(i,j),⟨⟨hr,hc'⟩,hc,hr'⟩,fun q a =>
      Prod.ext (hi _ ⟨a.1.1,a.2.1⟩) (hj _ ⟨a.2.2,a.1.2⟩)⟩

theorem exact_rank (V : Type) [Fintype V] (k : ℕ) (hn : 2*length k ≤ card V) :
    binaryRank (power (square V) k) = ((card V + 1)^2)^k := by
  rw [← pow_mul,mul_comm, pow_mul]
  apply le_antisymm
  · apply (square_upper V k).trans
    apply Nat.pow_le_pow_left
    have h : card (Row V k) = (card V + 1)^k := by simp [Row]
    rw [← h]
    exact rank_le ⟨Row V k,inferInstance,fun q r => q = r,entry,le_rfl,
      fun q _ c he hc => he ▸ hc,fun r _ h => ⟨r,⟨rfl,h⟩,fun _ h => h.1⟩⟩
  · rw [mixed_rank]
    exact bound V k hn

theorem length_mono : Monotone length := by
  intro i j h
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) h
  have hv : volume i ≤ volume j := Nat.mul_le_mul h3 h3
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)) _)
    (Nat.mul_le_mul (Nat.add_le_add_left hv _) hv)

theorem symmetric_spectrum (V : Type) [Fintype V] (m : ℕ) (hm : 2 ≤ m)
    (hn : 2*length (m*m) ≤ card V) :
    let A := square V
    ∃ b ≤ card V, m < b ∧
      binaryRank (power A b) = binaryRank A ^ b ∧
      (∀ k < m, binaryRank (power (power A b) k) = binaryRank (power A b) ^ k) ∧
      (∀ k ≥ m, binaryRank (power (power A b) k) < binaryRank (power A b) ^ k) := by
  have hv : 0 < card V := lt_of_lt_of_le (by unfold length; omega) hn
  have : Nonempty V := card_pos_iff.mp hv
  have early (k : ℕ) (hk : k ≤ m*m) :=
    exact_rank V k ((Nat.mul_le_mul_left 2 (length_mono hk)).trans hn)
  have hr : binaryRank (square V) = (card V + 1)^2 := by
    simpa only [one,pow_one] using early 1 (Nat.mul_pos (by omega) (by omega))
  apply block (square V) m (card V) hm
  · intro k hk
    rw [hr]
    exact early k hk
  · apply (square_upper V _).trans_lt
    rw [hr,← pow_mul,mul_comm 2,pow_mul]
    apply Nat.pow_lt_pow_left _ (by decide : 2 ≠ 0)
    generalize he : card V = n at hv ⊢
    cases n with
    | zero => omega
    | succ n =>
      have h := (graph V).drop n he.le
      rwa [he] at h

#print axioms exact_rank
#print axioms symmetric_spectrum
end Watson.Delay.Mixed
