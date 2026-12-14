import PrimeSupport

/-!
# Residues of numbers built from the prime factors of the modulus: proofs

Each theorem of `Challenge` is proved here from the library `PrimeSupport`, which makes the same
definitions and develops the proofs.
-/

namespace PrimeSupport.Statement

/-- **The conjecture in the Comments of OEIS A381803** (M. De Vlieger, 13 December 2026).
For a positive integer `n` that is neither squarefree nor a prime power,
`A381803(n) > 0`. -/
theorem a381803 : A381803Conjecture :=
  _root_.PrimeSupport.a381803

/-- **Fibre reduction.**  For `d > 0` and `u` coprime to `m`, the residue `d u` is in row
`d m` exactly when `u` is the remainder modulo `m` of a positive integer supported on the
primes of `d` that do not divide `m`.  The Lean statement uses natural-number remainder
also at `m = 0`. -/
theorem fibreReduction : FibreReduction :=
  _root_.PrimeSupport.fibreReduction

/-- **Missing residues.**  If `d > 1`, `m > 2` and every prime factor of `d` divides `m`,
then at least `φ(m) − 1` noncoprime residues are missing from row `d m`, including
`d m − d`.  For powerful `d m > 4` and `d` its radical, this follows from Cole Dexter's
unit criterion for A396324 and A396969.  See also the library theorem
`PrimeSupport.singleUnit`. -/
theorem missingBound : MissingBound :=
  _root_.PrimeSupport.missingBound

variable {S : Set ℕ} {d p q r x y : ℕ} in
/-- **Stable sets of primes.**  A set `S` of primes, finite or infinite, passes the local
tests exactly when it has at most one element, or is `{p, q}` with `p < q` and `q` a
base-`p` repunit of at least two digits, or is the set of all primes. -/
theorem supportClassification : SupportClassification :=
  _root_.PrimeSupport.supportClassification

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Two primes.**  For primes `p < q`, every prime is generated from `{p, q}` exactly when
`q` is not a base-`p` repunit of at least two digits.  This is a corollary of the
classification of stable sets. -/
theorem primeGeneration : PrimeGeneration :=
  _root_.PrimeSupport.primeGeneration

variable {n d p q : ℕ} in
/-- **Moduli.**  For `n > 0`, the set of prime factors of `n` is stable at `n` exactly when
`n` is `1`, a prime power, `12`, `24`, or `p q` with `p < q` primes and `q` a base-`p`
repunit of at least two digits.  The nonsquarefree case for non-prime-powers is Daniel
Zagaynov's theorem for OEIS A382438.  The exclusion of three distinct prime factors
follows from Eureka Cooper's theorem for OEIS A396967. -/
theorem modulusClassification : ModulusClassification :=
  _root_.PrimeSupport.modulusClassification

variable {n d p q : ℕ} in
/-- **Three prime factors.**  If `n > 0` has at least three distinct prime factors, some positive
integer supported on them leaves, modulo `n`, a positive remainder with a prime factor
that does not divide `n`.  This follows from E. Cooper's theorem for OEIS A396967. -/
theorem escape : Escape :=
  _root_.PrimeSupport.escape

variable {n p q m r : ℕ} in
/-- **Zero sets.**  For `n > 0`: `A381803(n) = 0` exactly when `n` is `1`, a prime, `4` or a
term of A381525; and `A395900(n) = 0` exactly when `n` is `1`, a prime power or a term of
A381525.  De Vlieger's A395900 already records vanishing on prime powers and on terms of
A381525. -/
theorem zeroClassification : ZeroClassification :=
  _root_.PrimeSupport.zeroClassification

variable {n p q m r : ℕ} in
/-- **Joint zero set.**  For `n > 0`: `A381803(n) = A381804(n) = 0` exactly when `n` is `1`,
a prime, `4` or `6`. -/
theorem jointClassification : JointClassification :=
  _root_.PrimeSupport.jointClassification

variable {n p q m r : ℕ} in
/-- **Two formula lines.**  `A381803` vanishes at every term of A381525, and `A381804`
vanishes at such a term only for `6`; `10` is a term with `A381804(10) > 0`; and
`14 / rad(14) ≤ A395900(14)`. -/
theorem formulaCorrections : FormulaCorrections :=
  _root_.PrimeSupport.formulaCorrections

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Three factors.**  For odd `n ≥ 5`, every `r` with `0 < r < 2n` and `r ≠ n` is the
remainder modulo `2n` of a product of three integers between `1` and `n − 1`. -/
theorem threeFactorCover : ThreeFactorCover :=
  _root_.PrimeSupport.threeFactorCover

variable {S T : Set ℕ} {p q x d : ℕ} in
/-- **Next prime.**  Every prime `ℓ > 5` is the remainder modulo `2p` of a product of three
positive integers below `p`, for some prime `p < ℓ`; and `7` is not the remainder modulo
`2p` of a product of two nonnegative integers below `p` for any prime `p < 7`. -/
theorem shortPrimeStep : ShortPrimeStep :=
  _root_.PrimeSupport.shortPrimeStep

/-- **Minus one.**  For a prime `d`, if a subgroup of the units modulo `d` contains the prime
divisors of each of its least positive representatives and also contains `−1`, it is the
whole unit group.  This follows by considering the least positive representative outside
the subgroup, in the spirit of the classical least-quadratic-nonresidue argument. -/
theorem minusOne : MinusOne :=
  _root_.PrimeSupport.minusOne

/-- **Two and three.**  A divisor-closed subgroup of the units modulo a prime `d` containing
the classes of `2` and `3` is the full unit group, apart from the proper subgroup of
nonzero squares at `d = 23`, whose least representatives are 1, 2, 3, 4, 6, 8, 9, 12, 13,
16 and 18. -/
theorem twoThree : TwoThree :=
  _root_.PrimeSupport.twoThree

/-- **The exception at 23.**  Modulo 23 there is a proper divisor-closed subgroup containing
the classes of `2` and `3`, and the least representatives of the nonzero squares are
1, 2, 3, 4, 6, 8, 9, 12, 13, 16 and 18. -/
theorem exception23 : Exception23 :=
  _root_.PrimeSupport.exception23

/-- **Generation from 2 and 3.**  For a prime `d ≥ 5`, starting from `2` and `3`, repeatedly
multiplying modulo `d` and adjoining the prime divisors of reached positive residues
produces every nonzero residue if `d ≠ 23`, and exactly the nonzero squares if `d = 23`.
This is the generation version of `twoThree`. -/
theorem reachAll : ReachAll :=
  _root_.PrimeSupport.reachAll

open PrimeSupport in
/-- **One prime modulus.**  In the least-remainder setting of M. De Vlieger's OEIS A381801,
suppose an arbitrary set `S` contains `2` and `3` and every nonzero remainder of a positive
integer supported on `S` modulo a prime `d ≥ 5` is again supported on `S`.  Then every
prime below `d` belongs to `S`, or `d = 23` and the primes below `d` in `S` are exactly
`2`, `3` and `13`.  The set `{2, 3, 13}` realizes the exception.  This is the
supported-remainder corollary of the arithmetic core of `twoThree`. -/
theorem singleModulus : SingleModulus :=
  _root_.PrimeSupport.singleModulus

open PrimeSupport in
variable {S : Set ℕ} {d p q r x y : ℕ} in
/-- **Prime tests.**  For a set of primes `S`, `PrimeTests S` holds exactly when `S` has at
most one element, is a pair `{p, q}` with primes `p < q` and `(p − 1) q + 1 = p ^ e`
for some `e ≥ 2`, or contains every prime smaller than any of its members. -/
theorem primeTestsClassification : PrimeTestsClassification :=
  _root_.PrimeSupport.primeTestsClassification

end PrimeSupport.Statement
