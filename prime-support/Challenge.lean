import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Residues of numbers built from the prime factors of the modulus: statements

Row `n` of OEIS A381801 (M. De Vlieger) lists the residues modulo `n` of the positive integers
all of whose prime factors divide `n`.  `Supported S x` says that `x` is positive and every prime
factor of `x` lies in `S`; `InRow n r` says that `r` is in row `n`; `missingCount n` is
A381803(n), the number of `r < n` that are not coprime to `n` and not in row `n`; `leakCount n`
is A381804(n); `partialMissing n` is A395900(n); `A381525 n` says that `n` is a term of A381525.
For a set `S` of primes, `StableAt S d` says that every positive integer supported on `S`
leaves, modulo `d`, a remainder that is `0` or supported on `S`.  `LocalTests S` asks this
at each prime of `S` and, when `2 ∈ S`, at twice each odd prime of `S`.  `Repunit p q`
says `(p − 1) q + 1 = p ^ e` for some `e ≥ 2`.

`A381803Conjecture` is the conjecture M. De Vlieger added to the Comments of A381803 on
13 December 2026.  The residue sequences, the objects they count and the conjecture are his.
For powerful k > 4 the witness k − rad(k) appears in R. Leshner's proof for A396969,
bnb9001's proof for A396324 and C. Dexter's note.  See Left to Solve, `open-math-agents`, pull
requests 36977, 41034, 81284 and 82384.  Dexter's *A residue class for every powerful integer
greater than four* (co-dex.io, 2026) gives the criterion for multiples of the radical with unit
quotient.

For a subgroup `H` of the units modulo `d`, `Mem H x` says that the class of `x` lies in `H`, and
`DivisorClosed H` says that every prime divisor of every least positive representative of `H`
lies in `H`; `squares23` lists the least positive representatives of the nonzero squares modulo
23.  `Reach d` is the least set containing `2` and `3` that is closed under multiplication modulo
`d` and under passing from a positive member to its prime divisors.  `PrimeTests S` asks for
`StableAt S p` at each `p ∈ S` only.  Specializing `twoThree` to the subgroup of squares yields,
by a paper argument, the classical square-root bound on the least quadratic nonresidue attributed
to Nagell by Moser, with odd-prime exceptions 3, 7 and 23.  C. J. Beisel's OEIS A351899 and
C. Dexter's note *A subgroup containment for prime nondivisors of a modulus* (co-dex.io, 2026)
treat the related case of a subgroup with two prime generators and a restriction on all least
representatives.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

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

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The residue class of the natural number `x` lies in the subgroup `H` of the units modulo `d`. -/
def Mem {d : ℕ} (H : Subgroup (ZMod d)ˣ) (x : ℕ) : Prop :=
  ∃ u ∈ H, ((u : (ZMod d)ˣ) : ZMod d) = (x : ZMod d)

/-- Every prime divisor of every least positive residue of `H` is again in `H`. -/
def DivisorClosed {d : ℕ} (H : Subgroup (ZMod d)ˣ) : Prop :=
  ∀ x p : ℕ, 0 < x → x < d → Mem H x → p.Prime → p ∣ x → Mem H p

/-- The least positive residues of the nonzero squares modulo 23. -/
def squares23 : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- A divisor-closed subgroup containing the class of -1 is the whole group. -/
def MinusOne : Prop :=
  ∀ d : ℕ, d.Prime → ∀ H : Subgroup (ZMod d)ˣ, DivisorClosed H → Mem H (d - 1) → H = ⊤

/-- A divisor-closed subgroup containing the classes of 2 and 3 is the whole group, except
modulo 23, where it may also be the group of squares. -/
def TwoThree : Prop :=
  ∀ d : ℕ, d.Prime → ∀ H : Subgroup (ZMod d)ˣ, DivisorClosed H → Mem H 2 → Mem H 3 →
    H = ⊤ ∨ (d = 23 ∧ ∀ x : ℕ, Mem H x ↔ x % 23 ∈ squares23)

/-- The exception is real: modulo 23 there is a proper divisor-closed subgroup containing
2 and 3, and `squares23` is the set of nonzero squares. -/
def Exception23 : Prop :=
  (∃ H : Subgroup (ZMod 23)ˣ, DivisorClosed H ∧ Mem H 2 ∧ Mem H 3 ∧ H ≠ ⊤) ∧
  ∀ x : ℕ, x < 23 → (x ∈ squares23 ↔ x ≠ 0 ∧ ∃ y : ℕ, y < 23 ∧ y * y % 23 = x)

/-- Residues obtained from 2 and 3 by multiplying two obtained residues modulo `d` and by
passing from an obtained positive residue to one of its prime divisors. -/
inductive Reach (d : ℕ) : ℕ → Prop
  | two : Reach d 2
  | three : Reach d 3
  | mul {a b : ℕ} : Reach d a → Reach d b → Reach d (a * b % d)
  | factor {x p : ℕ} : Reach d x → 0 < x → p.Prime → p ∣ x → Reach d p

/-- Modulo a prime `d ≥ 5`, every nonzero residue is reached from 2 and 3 exactly when
`d ≠ 23`; modulo 23 exactly the nonzero squares are reached. -/
def ReachAll : Prop :=
  (∀ d : ℕ, d.Prime → 5 ≤ d → ((∀ x : ℕ, 0 < x → x < d → Reach d x) ↔ d ≠ 23)) ∧
  ∀ x : ℕ, Reach 23 x ↔ x ∈ squares23

/-- An arbitrary set of natural numbers containing 2 and 3 whose supported positive integers
are closed under nonzero least remainders modulo a prime d ≥ 5 contains every prime below d, or
d = 23 and the primes in the set below 23 are exactly 2, 3 and 13. The set {2, 3, 13} is stable
at 23. -/
def SingleModulus : Prop :=
  (∀ (S : Set ℕ) (d : ℕ), d.Prime → 5 ≤ d → 2 ∈ S → 3 ∈ S → PrimeSupport.StableAt S d →
    (∀ p : ℕ, p.Prime → p < d → p ∈ S) ∨
    (d = 23 ∧ ∀ p : ℕ, p.Prime → p < 23 → (p ∈ S ↔ p = 2 ∨ p = 3 ∨ p = 13))) ∧
  PrimeSupport.StableAt {2, 3, 13} 23

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open PrimeSupport in
/-- Stability at every member of S. No conditions are imposed at other moduli. -/
def PrimeTests (S : Set ℕ) : Prop :=
  ∀ p ∈ S, StableAt S p

open PrimeSupport in
/-- A set of primes passes the prime tests exactly when it has at most one element, is a
repunit pair, or contains with each of its primes every smaller prime. -/
def PrimeTestsClassification : Prop :=
  ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
    (PrimeTests S ↔ S.Subsingleton ∨
      (∃ p q : ℕ, p < q ∧ S = {p, q} ∧ Repunit p q) ∨
      (∀ p ∈ S, ∀ q : ℕ, q.Prime → q < p → q ∈ S))

end PrimeSupport

namespace PrimeSupport.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **The conjecture in the Comments of OEIS A381803** (M. De Vlieger, 13 December 2026).
For a positive integer `n` that is neither squarefree nor a prime power,
`A381803(n) > 0`. -/
theorem a381803 : A381803Conjecture := by
  sorry

/-- **Fibre reduction.**  For `d > 0` and `u` coprime to `m`, the residue `d u` is in row
`d m` exactly when `u` is the remainder modulo `m` of a positive integer supported on the
primes of `d` that do not divide `m`.  The Lean statement uses natural-number remainder
also at `m = 0`. -/
theorem fibreReduction : FibreReduction := by
  sorry

/-- **Missing residues.**  If `d > 1`, `m > 2` and every prime factor of `d` divides `m`,
then at least `φ(m) − 1` noncoprime residues are missing from row `d m`, including
`d m − d`.  For powerful `d m > 4` and `d` its radical, this follows from Cole Dexter's
unit criterion for A396324 and A396969.  See also the library theorem
`PrimeSupport.singleUnit`. -/
theorem missingBound : MissingBound := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {S : Set ℕ} {d p q r x y : ℕ} in
/-- **Stable sets of primes.**  A set `S` of primes, finite or infinite, passes the local
tests exactly when it has at most one element, or is `{p, q}` with `p < q` and `q` a
base-`p` repunit of at least two digits, or is the set of all primes. -/
theorem supportClassification : SupportClassification := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Two primes.**  For primes `p < q`, every prime is generated from `{p, q}` exactly when
`q` is not a base-`p` repunit of at least two digits.  This is a corollary of the
classification of stable sets. -/
theorem primeGeneration : PrimeGeneration := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {n d p q : ℕ} in
/-- **Moduli.**  For `n > 0`, the set of prime factors of `n` is stable at `n` exactly when
`n` is `1`, a prime power, `12`, `24`, or `p q` with `p < q` primes and `q` a base-`p`
repunit of at least two digits.  The nonsquarefree case for non-prime-powers is Daniel
Zagaynov's theorem for OEIS A382438.  The exclusion of three distinct prime factors
follows from Eureka Cooper's theorem for OEIS A396967. -/
theorem modulusClassification : ModulusClassification := by
  sorry

variable {n d p q : ℕ} in
/-- **Three prime factors.**  If `n > 0` has at least three distinct prime factors, some positive
integer supported on them leaves, modulo `n`, a positive remainder with a prime factor
that does not divide `n`.  This follows from E. Cooper's theorem for OEIS A396967. -/
theorem escape : Escape := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {n p q m r : ℕ} in
/-- **Zero sets.**  For `n > 0`: `A381803(n) = 0` exactly when `n` is `1`, a prime, `4` or a
term of A381525; and `A395900(n) = 0` exactly when `n` is `1`, a prime power or a term of
A381525.  De Vlieger's A395900 already records vanishing on prime powers and on terms of
A381525. -/
theorem zeroClassification : ZeroClassification := by
  sorry

variable {n p q m r : ℕ} in
/-- **Joint zero set.**  For `n > 0`: `A381803(n) = A381804(n) = 0` exactly when `n` is `1`,
a prime, `4` or `6`. -/
theorem jointClassification : JointClassification := by
  sorry

variable {n p q m r : ℕ} in
/-- **Two formula lines.**  `A381803` vanishes at every term of A381525, and `A381804`
vanishes at such a term only for `6`; `10` is a term with `A381804(10) > 0`; and
`14 / rad(14) ≤ A395900(14)`. -/
theorem formulaCorrections : FormulaCorrections := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Three factors.**  For odd `n ≥ 5`, every `r` with `0 < r < 2n` and `r ≠ n` is the
remainder modulo `2n` of a product of three integers between `1` and `n − 1`. -/
theorem threeFactorCover : ThreeFactorCover := by
  sorry

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Next prime.**  Every prime `ℓ > 5` is the remainder modulo `2p` of a product of three
positive integers below `p`, for some prime `p < ℓ`; and `7` is not the remainder modulo
`2p` of a product of two nonnegative integers below `p` for any prime `p < 7`. -/
theorem shortPrimeStep : ShortPrimeStep := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- **Minus one.**  For a prime `d`, if a subgroup of the units modulo `d` contains the prime
divisors of each of its least positive representatives and also contains `−1`, it is the
whole unit group.  This follows by considering the least positive representative outside
the subgroup, in the spirit of the classical least-quadratic-nonresidue argument. -/
theorem minusOne : MinusOne := by
  sorry

/-- **Two and three.**  A divisor-closed subgroup of the units modulo a prime `d` containing
the classes of `2` and `3` is the full unit group, apart from the proper subgroup of
nonzero squares at `d = 23`, whose least representatives are 1, 2, 3, 4, 6, 8, 9, 12, 13,
16 and 18. -/
theorem twoThree : TwoThree := by
  sorry

/-- **The exception at 23.**  Modulo 23 there is a proper divisor-closed subgroup containing
the classes of `2` and `3`, and the least representatives of the nonzero squares are
1, 2, 3, 4, 6, 8, 9, 12, 13, 16 and 18. -/
theorem exception23 : Exception23 := by
  sorry

/-- **Generation from 2 and 3.**  For a prime `d ≥ 5`, starting from `2` and `3`, repeatedly
multiplying modulo `d` and adjoining the prime divisors of reached positive residues
produces every nonzero residue if `d ≠ 23`, and exactly the nonzero squares if `d = 23`.
This is the generation version of `twoThree`. -/
theorem reachAll : ReachAll := by
  sorry

open PrimeSupport in
/-- **One prime modulus.**  In the least-remainder setting of M. De Vlieger's OEIS A381801,
suppose an arbitrary set `S` contains `2` and `3` and every nonzero remainder of a positive
integer supported on `S` modulo a prime `d ≥ 5` is again supported on `S`.  Then every
prime below `d` belongs to `S`, or `d = 23` and the primes below `d` in `S` are exactly
`2`, `3` and `13`.  The set `{2, 3, 13}` realizes the exception.  This is the
supported-remainder corollary of the arithmetic core of `twoThree`. -/
theorem singleModulus : SingleModulus := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open PrimeSupport in
variable {S : Set ℕ} {d p q r x y : ℕ} in
/-- **Prime tests.**  For a set of primes `S`, `PrimeTests S` holds exactly when `S` has at
most one element, is a pair `{p, q}` with primes `p < q` and `(p − 1) q + 1 = p ^ e`
for some `e ≥ 2`, or contains every prime smaller than any of its members. -/
theorem primeTestsClassification : PrimeTestsClassification := by
  sorry

end PrimeSupport.Statement
