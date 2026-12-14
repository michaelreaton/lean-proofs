import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Prime.Basic
import PrimeSupport.PrimeSupportStatements

/-! Subgroups of the units modulo a prime whose least positive residues are closed under
taking prime divisors, and the residues reachable from 2 and 3 by multiplying modulo `d` and
factoring. Statements only. -/

namespace PrimeSupport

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

end PrimeSupport
