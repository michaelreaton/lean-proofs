import Watson.DelayPowers

/-!
# Exponential divergence after a strict failure

All estimates here use natural numbers. If rank first falls at m,
one can take a block of length m times one plus the rank at m to
obtain a factor of two, and repeat that block arbitrarily often.
-/

namespace Watson.Delay

private lemma bernoulli (a b : ℕ) (h : a < b) (n : ℕ) :
    (a+1+n) * a^n ≤ (a+1) * b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : (a+1+(n+1)) * a ≤ (a+1+n) * b := by
      calc
        _ = (a+1+n)*a + a := by ring
        _ ≤ (a+1+n)*a + (a+1+n) := by omega
        _ = (a+1+n)*(a+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    calc
      _ = ((a+1+(n+1))*a)*a^n := by rw [pow_succ]; ring
      _ ≤ ((a+1+n)*b)*a^n := Nat.mul_le_mul_right _ hh
      _ = ((a+1+n)*a^n)*b := by ring
      _ ≤ ((a+1)*b^n)*b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private lemma double (a b : ℕ) (h : a < b) : 2*a^(a+1) ≤ b^(a+1) := by
  have he := bernoulli a b h (a+1)
  rw [show a+1+(a+1) = (a+1)*2 by omega, Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_left he (Nat.succ_pos _)

theorem ratio {X : Type} [Fintype X] (A : X → X → Prop) {m : ℕ}
    (hm : 0 < m) (h : binaryRank (power A m) < binaryRank A^m) :
    ∃ b > 0, ∀ t k : ℕ, b*t ≤ k →
      2^t * binaryRank (power A k) ≤ binaryRank A ^ k := by
  let a := binaryRank (power A m)
  let b := m * (a+1)
  have hb : 2 * binaryRank (power A b) ≤ binaryRank A ^ b := by
    unfold b
    rw [pow_mul,mul_comm m (a+1),← regroup]
    exact (Nat.mul_le_mul_left 2 (upper _ _)).trans (double _ _ h)
  refine ⟨b,Nat.mul_pos hm (Nat.succ_pos _),?_⟩
  intro t k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 2^t * binaryRank (power A (b*t)) ≤ binaryRank A ^ (b*t) := by
    rw [pow_mul,mul_comm b t,← regroup]
    have hh := Nat.pow_le_pow_left hb t
    rw [mul_pow] at hh
    exact (Nat.mul_le_mul_left _ (upper _ _)).trans hh
  rw [pow_add]
  apply (Nat.mul_le_mul_left _ (split A (b*t) n)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul h1 (upper _ _)

#print axioms ratio
end Watson.Delay
