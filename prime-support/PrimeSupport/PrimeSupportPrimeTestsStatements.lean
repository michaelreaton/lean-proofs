import PrimeSupport.PrimeSupportStatements

/-! Sets of primes whose supported numbers are closed under least remainders modulo each prime
of the set, without the doubled moduli of `PrimeSupport.LocalTests`. Statement only. -/

namespace PrimeSupport

open PrimeSupport

/-- Stability at every member of S. No conditions are imposed at other moduli. -/
def PrimeTests (S : Set ℕ) : Prop :=
  ∀ p ∈ S, StableAt S p

/-- A set of primes passes the prime tests exactly when it has at most one element, is a
repunit pair, or contains with each of its primes every smaller prime. -/
def PrimeTestsClassification : Prop :=
  ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
    (PrimeTests S ↔ S.Subsingleton ∨
      (∃ p q : ℕ, p < q ∧ S = {p, q} ∧ Repunit p q) ∨
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q < p → q ∈ S))

end PrimeSupport
