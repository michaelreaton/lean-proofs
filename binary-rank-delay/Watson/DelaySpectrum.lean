import Watson.DelayFull
import Watson.DelayPowers
import Watson.WatsonClassification

/-!
# Every first failing power occurs for binary rank

Watson (arXiv:1603.07779, §4) asked about multiplicativity and proposed
a specific matrix. Obuchi (Zenodo 24586599, §4) and Nishida
(arXiv:2612.00585, §7) ask for its first failing power. Here we vary the
matrix. We prescribe the first failure arbitrarily, even among powers
of augmented incidence matrices of complete graphs.

Choose a base matrix with equality through m² and with some later drop.
If d is its first failing exponent, group its coordinates into blocks of
length b = ⌊d/m⌋ + 1. Then (m−1)b < d ≤ mb. This does not require an
exact formula for d as a function of the number of vertices.
-/

namespace Watson.Delay
open Fintype
open scoped Classical

theorem width_mono : Monotone width := by
  intro i j h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.pow_le_pow_right (by decide : 0 < 5) h))) _

theorem block {R C : Type} [Fintype R] (A : R → C → Prop)
    (m n : ℕ) (hm : 2 ≤ m)
    (early : ∀ k ≤ m*m, binaryRank (power A k) = binaryRank A ^ k)
    (late : binaryRank (power A n) < binaryRank A ^ n) :
    ∃ b ≤ n, m < b ∧
      binaryRank (power A b) = binaryRank A ^ b ∧
      (∀ k < m, binaryRank (power (power A b) k) = binaryRank (power A b) ^ k) ∧
      (∀ k ≥ m, binaryRank (power (power A b) k) < binaryRank (power A b) ^ k) := by
  let F (k : ℕ) := binaryRank (power A k) < binaryRank A ^ k
  have he : ∃ k, F k := ⟨n,late⟩
  let d := Nat.find he
  have hd : F d := Nat.find_spec he
  have hdn : d ≤ n := Nat.find_min' he late
  have hdm : m*m < d := lt_of_not_ge fun h => (early d h).not_lt hd
  have good (k : ℕ) (hk : k < d) : binaryRank (power A k) = binaryRank A ^ k :=
    le_antisymm (upper A k) (not_lt.mp (Nat.find_min he hk))
  have hm' : 0 < m := by omega
  have hd' : 0 < d := by omega
  have hA : 0 < binaryRank A := by
    by_contra! h
    have ha := Nat.eq_zero_of_le_zero h
    have := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hd)
    exact this (by rw [ha,zero_pow hd'.ne'])
  let b := d/m + 1
  have hb : m < b := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm').mpr hdm.le)
  have hb1 : d ≤ m*b := by
    have h := (Nat.div_lt_iff_lt_mul hm').mp (show d/m < b from Nat.lt_succ_self _)
    rw [mul_comm]
    exact h.le
  have hb2 : m*b ≤ d+m := by
    unfold b
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le d m) _
  have prior (k : ℕ) (hk : k < m) : k*b < d := by
    have h := Nat.mul_le_mul_right b (show k+1 ≤ m from hk)
    rw [Nat.succ_mul] at h
    omega
  have hbd : b < d := by simpa using prior 1 hm
  refine ⟨b,hbd.le.trans hdn,hb,good _ hbd,?_,?_⟩
  · intro k hk
    rw [regroup,good _ (prior k hk),good _ hbd,← pow_mul,mul_comm k b]
  · intro k hk
    rw [regroup,good _ hbd,← pow_mul,mul_comm b k]
    exact persist A hd (hb1.trans (Nat.mul_le_mul_right _ hk)) hA

/-- All prescribed thresholds up to m can be obtained by reblocking
one and the same base on any alphabet of size at least width (m*m). -/
theorem spectrum (V : Type) [Fintype V] (m : ℕ) (hm : 2 ≤ m)
    (hn : width (m*m) ≤ card V) :
    let A := (graph V).inc
    ∃ b ≤ card V, m < b ∧
      binaryRank (power A b) = binaryRank A ^ b ∧
      (∀ k < m, binaryRank (power (power A b) k) = binaryRank (power A b) ^ k) ∧
      (∀ k ≥ m, binaryRank (power (power A b) k) < binaryRank (power A b) ^ k) := by
  let A := (graph V).inc
  have hv : 0 < card V := lt_of_lt_of_le (by unfold width; omega) hn
  have : Nonempty V := card_pos_iff.mp hv
  have hm1 : 1 ≤ m*m := Nat.mul_pos (by omega) (by omega)
  have hr : binaryRank A = card V + 1 := by
    simpa only [one,pow_one] using full_rank V 1 ((width_mono hm1).trans hn)
  apply block A m (card V) hm
  · intro k hk
    rw [hr]
    exact full_rank V k ((width_mono hk).trans hn)
  · rw [hr]
    generalize he : card V = n at hv ⊢
    cases n with
    | zero => omega
    | succ n =>
      have h := (graph V).drop n he.le
      rwa [he] at h

/-- For every integer m ≥ 2 there is a finite zero-one matrix whose
binary rank is multiplicative on its powers exactly up to m−1. -/
theorem prescribed_failure (m : ℕ) (hm : 2 ≤ m) :
    ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C) (B : R → C → Prop),
      (∀ k < m, binaryRank (power B k) = binaryRank B ^ k) ∧
      (∀ k ≥ m, binaryRank (power B k) < binaryRank B ^ k) := by
  let V := Fin (width (m*m))
  obtain ⟨b,_,_,_,he,hl⟩ := spectrum V m hm (card_fin _).ge
  exact ⟨Row V b,Col V b,inferInstance,inferInstance,power (graph V).inc b,he,hl⟩

#print axioms block
#print axioms spectrum
#print axioms prescribed_failure
end Watson.Delay
