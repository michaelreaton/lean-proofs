import PrimeSupport.PrimeSupportStatements

namespace PrimeSupport

/-- Start with the prime members of the seed.  Reduce a generated prime, or a product of
two positive supported integers each below the modulus, modulo a generated prime or twice
a generated odd prime when 2 has also been generated.  Adjoin any prime divisor of a
nonzero remainder.  The factors in a product may use only primes already generated. -/
inductive Generated (seed : Set ℕ) : ℕ → Prop
  | initial {p} : p ∈ seed → p.Prime → Generated seed p
  | single {d x ℓ} : Generated seed d → Generated seed x →
      x % d ≠ 0 → Nat.Prime ℓ → ℓ ∣ x % d → Generated seed ℓ
  | double {p x ℓ} : Generated seed 2 → Generated seed p → 2 < p → Generated seed x →
      x % (2*p) ≠ 0 → Nat.Prime ℓ → ℓ ∣ x % (2*p) → Generated seed ℓ
  | product {d a b ℓ} : Generated seed d → 0 < a → a < d → 0 < b → b < d →
      (∀ t : ℕ, t.Prime → t ∣ a → Generated seed t) →
      (∀ t : ℕ, t.Prime → t ∣ b → Generated seed t) →
      a*b % d ≠ 0 → Nat.Prime ℓ → ℓ ∣ a*b % d → Generated seed ℓ
  | doubleProduct {p a b ℓ} : Generated seed 2 → Generated seed p → 2 < p →
      0 < a → a < 2*p → 0 < b → b < 2*p →
      (∀ t : ℕ, t.Prime → t ∣ a → Generated seed t) →
      (∀ t : ℕ, t.Prime → t ∣ b → Generated seed t) →
      a*b % (2*p) ≠ 0 → Nat.Prime ℓ → ℓ ∣ a*b % (2*p) → Generated seed ℓ

/-- Exact two-prime generation criterion. -/
def PrimeGeneration : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ((∀ ℓ : ℕ, ℓ.Prime → Generated {p,q} ℓ) ↔ ¬ Repunit p q)

/-- A bounded construction requiring no primality assumption on n. -/
def ThreeFactorCover : Prop :=
  ∀ n r : ℕ, 5 ≤ n → Odd n → 0 < r → r < 2*n → r ≠ n →
    ∃ a b c : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ 0 < c ∧ c < n ∧
      a*b*c % (2*n) = r

/-- Sharpness and a bound for reaching each next prime from smaller numbers. -/
def ShortPrimeStep : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → 5 < ℓ →
    ∃ p a b c : ℕ, p.Prime ∧ p < ℓ ∧ 0 < a ∧ a < p ∧ 0 < b ∧ b < p ∧
      0 < c ∧ c < p ∧ a*b*c % (2*p) = ℓ) ∧
  ¬ ∃ p a b : ℕ, p.Prime ∧ p < 7 ∧ a < p ∧ b < p ∧ a*b % (2*p) = 7

end PrimeSupport
