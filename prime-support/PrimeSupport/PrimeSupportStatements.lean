import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Prime supports stable under taking least nonnegative residues. -/

namespace PrimeSupport

/-- Support containment for positive integers. The set of primes may be infinite. -/
def Supported (S : Set ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ∈ S

/-- Reduction is allowed to return zero, as in OEIS A381801. -/
def StableAt (S : Set ℕ) (d : ℕ) : Prop :=
  ∀ x, Supported S x → x % d ≠ 0 → Supported S (x % d)

/-- For a set of primes, test each member and, if 2 belongs to the set,
twice each odd member. -/
def LocalTests (S : Set ℕ) : Prop :=
  (∀ p ∈ S, StableAt S p) ∧ (2 ∈ S → ∀ p ∈ S, 2 < p → StableAt S (2*p))

/-- For p ≥ 2, q is a base-p repunit with at least two digits. -/
def Repunit (p q : ℕ) : Prop :=
  ∃ e : ℕ, 2 ≤ e ∧ (p - 1) * q + 1 = p ^ e

/-- Classification including infinite supports and the empty support. -/
def SupportClassification : Prop :=
  ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
    (LocalTests S ↔ S.Subsingleton ∨
      (∃ p q : ℕ, p < q ∧ S = {p, q} ∧ Repunit p q) ∨ S = {p | Nat.Prime p})

/-- The full classification of moduli, including the previously studied
nonsquarefree case. For non-prime-powers greater than one this classifies A382438. -/
def ModulusClassification : Prop :=
  ∀ n : ℕ, 0 < n →
    (StableAt {p | Nat.Prime p ∧ p ∣ n} n ↔
      n = 1 ∨ IsPrimePow n ∨ n = 12 ∨ n = 24 ∨
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ n = p*q ∧ Repunit p q)

/-- Every non-prime-power with at least three distinct prime factors has
a positive remainder with a prime factor outside the original support. -/
def Escape : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    ∃ x : ℕ, 0 < x ∧ (∀ p : ℕ, p.Prime → p ∣ x → p ∣ n) ∧
      0 < x % n ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ x % n ∧ ¬ ℓ ∣ n

end PrimeSupport
