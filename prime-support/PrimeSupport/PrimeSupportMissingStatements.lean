import PrimeSupport.PrimeSupportStatements

namespace PrimeSupport

/-- Membership in row n of OEIS A381801. The support condition is
equivalent to rad(x) dividing n for positive x. -/
def InRow (n r : ℕ) : Prop :=
  ∃ x : ℕ, Supported {p | Nat.Prime p ∧ p ∣ n} x ∧ x % n = r

/-- OEIS A381803. -/
noncomputable def missingCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun r => ¬ r.Coprime n ∧ ¬ InRow n r).card

/-- In a gcd stratum d of n = d*m, only primes from d absent from m
can contribute to the unit part of a reachable residue. -/
def FibreReduction : Prop :=
  ∀ d m u : ℕ, 0 < d → u.Coprime m →
    (InRow (d*m) (d*u) ↔
      ∃ y, Supported {p | Nat.Prime p ∧ p ∣ d ∧ ¬ p ∣ m} y ∧ y % m = u)

/-- A whole stratum collapses to one residue if no prime is removed. -/
def MissingBound : Prop :=
  ∀ d m : ℕ, 1 < d → 2 < m → (∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) →
    Nat.totient m - 1 ≤ missingCount (d*m) ∧ ¬ InRow (d*m) (d*m-d)

/-- Michael De Vlieger, OEIS A381803, Comments, 13 December 2026. -/
def A381803Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n → ¬ IsPrimePow n → 0 < missingCount n

end PrimeSupport
