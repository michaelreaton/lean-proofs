import PrimeSupport.PrimeSupportMissingStatements

namespace PrimeSupport

/-- Number of distinct remainders modulo n of p^i for i ≥ 0, including p^0 = 1. -/
noncomputable def powerCount (n p : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun r => ∃ i : ℕ, p^i % n = r).card

/-- The cardinality definition in OEIS A381525. -/
def A381525 (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q ∧
    powerCount n p = q ∧ powerCount n q = p

/-- OEIS A381804, counting nonzero remainders introducing an outside prime. -/
noncomputable def leakCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun r => InRow n r ∧ r ≠ 0 ∧
    ∃ a : ℕ, a.Prime ∧ a ∣ r ∧ ¬ a ∣ n).card

/-- OEIS A395900, using its Comments and its program to make the
quantifier over lifts explicit. -/
noncomputable def partialMissing (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun r => ¬ r.Coprime n ∧ ¬ InRow n r ∧
    ∃ a : ℕ, a.Prime ∧ a ∣ n ∧ ¬ a ∣ r).card

def ZeroClassification : Prop :=
  ∀ n : ℕ, 0 < n →
    (missingCount n = 0 ↔ n = 1 ∨ n.Prime ∨ n = 4 ∨ A381525 n) ∧
    (partialMissing n = 0 ↔ n = 1 ∨ IsPrimePow n ∨ A381525 n)

def JointClassification : Prop :=
  ∀ n : ℕ, 0 < n →
    (missingCount n = 0 ∧ leakCount n = 0 ↔ n = 1 ∨ n.Prime ∨ n = 4 ∨ n = 6)

def FormulaCorrections : Prop :=
  (∀ n, A381525 n → missingCount n = 0 ∧ (leakCount n = 0 ↔ n = 6)) ∧
  (A381525 10 ∧ 0 < leakCount 10) ∧
  (14 / (∏ p ∈ Nat.primeFactors 14, p) ≤ partialMissing 14)

end PrimeSupport
