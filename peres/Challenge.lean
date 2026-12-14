import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Mul

/-!
# A bound-entangled two-qutrit state that violates a Bell inequality: statements

T. Vértesi and N. Brunner, *Disproving the Peres conjecture by showing Bell nonlocality from
bound entanglement*, Nat. Commun. 5 (2014), 5297, arXiv:1405.4502.  Alice has three binary tests
`A x`, Bob a ternary measurement `B` and a binary test `Y`, all on `ℂ³`; `experiment` keeps the
ten probabilities that enter their inequality (4), written as the linear functional `score`
(their (4) after eliminating Alice's marginal by no-signalling and interchanging Alice's first two
settings).  `Local` is the closed convex hull of the product responses projected to those
coordinates, `Separable` the closed convex hull of product states, `pt` the partial transpose on
Bob's factor, `copies n ρ` the state `ρ^{⊗n}` with Alice's factors first, and `attainable` the
closure of everything separable operations with postselection reach.  The witness `liftQ Exact.R`
is a rational state, not the state of Vértesi and Brunner.  `Game.quantumWin` and
`Game.classicalWin` are the winning probabilities of the `n`-fold threshold game.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

noncomputable section

namespace Peres

section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

abbrev Q := Fin 3
abbrev Op (ι : Type) := Matrix ι ι ℂ
abbrev Data := (Q → ℝ) × ℝ × (Q → ℝ) × (Q → ℝ)

end

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def score : Data →ₗ[ℝ] ℝ where
  toFun p := (∑ x, (p.2.2.1 x - p.2.2.2 x)) - 2 * p.2.1
  map_add' p q := by simp [Fin.sum_univ_succ]; ring
  map_smul' r p := by simp [Fin.sum_univ_succ]; ring

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
/-- All stochastic responses conditioned on a single hidden variable. -/
def products : Set Data :=
  {p | ∃ (a q : Q → ℝ) (y : ℝ), (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
    p = (q, y, fun i => a i * y, fun i => a i * q i)}

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
/-- Includes arbitrary mixtures and limits of local strategies. -/
def Local (p : Data) := p ∈ closedConvexHull ℝ products

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
/-- Necessary conditions for subnormalized no-signalling statistics of mass m.
For each x the joint yes probability is at most Bob's yes probability.
The difference of joint probabilities is at most the mass of Bob not x
(by the common Alice marginal). These relaxations suffice even if Eve
chooses a different no-signalling box for each value of her guess. -/
def NS (m : ℝ) (p : Data) : Prop :=
  ∑ i, p.1 i = m ∧ 0 ≤ p.2.1 ∧ ∀ i, p.2.2.1 i - p.2.2.2 i ≤ p.2.1 ∧
    p.2.2.1 i - p.2.2.2 i ≤ m - p.1 i

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def Density {ι : Type} [Fintype ι] (ρ : Op ι) := ρ.PosSemidef ∧ ρ.trace = 1

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def Effect (A : Op Q) := A.PosSemidef ∧ (1 - A).PosSemidef

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def Tests (A B : Q → Op Q) (Y : Op Q) :=
  (∀ i, Effect (A i)) ∧ (∀ i, (B i).PosSemidef) ∧ (∑ i, B i) = 1 ∧ Effect Y

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def born {ι : Type} [Fintype ι] (ρ M : Op ι) := (ρ * M).trace.re

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def experiment (A B : Q → Op Q) (Y : Op Q) : Op (Q × Q) →ₗ[ℝ] Data where
  toFun ρ := (fun i => born ρ ((1 : Op Q) ⊗ₖ B i), born ρ ((1 : Op Q) ⊗ₖ Y),
    fun i => born ρ (A i ⊗ₖ Y), fun i => born ρ (A i ⊗ₖ B i))
  map_add' ρ σ := by ext <;> simp [born, add_mul]
  map_smul' r ρ := by ext <;> simp [born, Complex.real_smul]

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
def Separable (ρ : Op (Q × Q)) :=
  ρ ∈ closedConvexHull ℝ {w | ∃ σ τ : Op Q, Density σ ∧ Density τ ∧ w = σ ⊗ₖ τ}

end Peres

namespace Peres.Exact

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open Matrix
open scoped Kronecker

def a : ℚ := 918814868 / 10^8
def b : ℚ := 16748305 / 10^8
def c : ℚ := 298419437 / 10^8
def t : ℚ := 31699908 / 10^8

end

section
open Matrix
open scoped Kronecker

def P : Q → ℚ := ![2,-1,-1]
def D : Q → ℚ := ![0,1,-1]

end

open Matrix in
open scoped Kronecker in
def V : Matrix (Q × Q) (Fin 4) ℚ := Matrix.of fun ij =>
  let x := P ij.1
  let y := D ij.1
  let z := -D ij.2
  let w := P ij.2
  ![x*z+y*w, a*(x*w+3*y*z)+2*b*x-2*c*w, a*(x*z-y*w)+2*b*y+2*c*z,
    -x*w+3*y*z+4*b*c]

open Matrix in
open scoped Kronecker in
def weights : Fin 4 → ℚ := fun i =>
  ![3*(2*a*a-1),1,3,1] i / (144 * (2*a*a+b*b+c*c+b*b*c*c))

open Matrix in
open scoped Kronecker in
def R : Matrix (Q × Q) (Q × Q) ℚ := V * diagonal weights * Vᵀ

section
open Matrix
open scoped Kronecker

def ax (i j : Q) : ℚ := if i = j then 1 + 2*t else 1-t
def X (i : Q) : Matrix Q Q ℚ := Matrix.of fun j k => ax i j * ax i k / (3+6*t*t)
def Z (i : Q) : Matrix Q Q ℚ := Matrix.of fun j k => if i = j ∧ i = k then 1 else 0
def U : Matrix Q Q ℚ := Matrix.of fun _ _ => 1/3

end

end Peres.Exact

namespace Peres

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ι κ : Type} in
/-- Transpose Bob's indices only. -/
def pt (ρ : Op (ι × κ)) : Op (ι × κ) :=
  Matrix.of fun i j => ρ (i.1, j.2) (j.1, i.2)

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ι κ : Type} in
/-- n independent copies, grouped Alice first, then Bob. -/
def copies (n : ℕ) (ρ : Op (ι × κ)) : Op ((Fin n → ι) × (Fin n → κ)) :=
  Matrix.of fun i j => ∏ k, ρ (i.1 k, i.2 k) (j.1 k, j.2 k)

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix Exact in
open scoped Kronecker ComplexOrder in
variable {ι κ : Type} in
def liftQ (M : Matrix ι κ ℚ) := M.map (Rat.castHom ℂ)

section
open Matrix Exact
open scoped Kronecker ComplexOrder
variable {ι κ : Type}

def alice (i : Q) : Op Q := liftQ (X i)
def bob (i : Q) : Op Q := liftQ (Z i)
def yes : Op Q := liftQ U

end

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
/-- The cone generated recursively by local filters and classical branching.
The starting pair of registers is fixed. The constructors describe an
initial state, another local product operation and pooling branches. -/
inductive Reach {ι κ : Type} (ρ : Op (ι × κ)) :
    {α β : Type} → Op (α × β) → Prop where
  | start : Reach ρ ρ
  | step {α β γ δ : Type} [Fintype α] [Fintype β] {σ : Op (α × β)}
      (prev : Reach ρ σ) (L : Matrix γ α ℂ) (R : Matrix δ β ℂ) :
      Reach ρ ((L ⊗ₖ R) * σ * (L ⊗ₖ R)ᴴ)
  | pool {α β : Type} {m : ℕ} (σ : Fin m → Op (α × β)) (prev : ∀ i, Reach ρ (σ i)) :
      Reach ρ (∑ i, σ i)

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ι κ α β : Type} {d : ℕ} in
/-- The standard unit maximally entangled vector for d > 0. -/
def phi (d : ℕ) (i : Fin d × Fin d) : ℂ :=
  if i.1 = i.2 then (Real.sqrt d : ℂ)⁻¹ else 0

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ι κ α β : Type} {d : ℕ} in
def overlap (σ : Op (Fin d × Fin d)) := (star (phi d) ⬝ᵥ σ *ᵥ phi d).re

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ι κ α β : Type} {d : ℕ} in
def attainable (ρ : Op (ι × κ)) (d : ℕ) :=
  closure {σ : Op (Fin d × Fin d) | Reach ρ σ}

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

end Peres

namespace Peres.Law

variable {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (ν : Law β) {n : ℕ} in
def E (f : α → ℝ) := ∑ x, μ.w x * f x

variable {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (ν : Law β) {n : ℕ} in
def iid (m : ℕ) : Law (Fin m → α) where
  w x := ∏ i, μ.w (x i)
  nn x := Finset.prod_nonneg fun _ _ => μ.nn _
  mass := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ i => μ.w i)]
    simp [μ.mass]

end Peres.Law

namespace Peres.Game

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def μ : Law Q := ⟨fun _ => 1/3, by intro; norm_num, by simp [Q]⟩
def ν : Law Bool := ⟨fun _ => 1/2, by intro; norm_num, by simp⟩

def pay (x : Q) (y a : Bool) (b : Q) : ℝ :=
  if y then
    if b = 0 then (if a then 1 else -2) else 0
  else if a ∧ b = x then -3 else 0

variable {n k : ℕ} in
abbrev Vec (n : ℕ) (α : Type) := Fin n → α

variable {n k : ℕ} in
def win (x : Vec n Q) (y a : Vec n Bool) (b : Vec n Q) : ℝ :=
  if n / (10000 : ℝ) ≤ ∑ i, pay (x i) (y i) (a i) (b i) then 1 else 0

variable {n k : ℕ} in
def classicalWin (A : Vec n Q → Vec n Bool) (B : Vec n Bool → Vec n Q) : ℝ :=
  (μ.iid n).E fun x => (ν.iid n).E fun y => win x y (A x) (B y)

end Peres.Game

namespace Peres

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Game Matrix in
open scoped ComplexOrder MatrixOrder Kronecker in
variable {n : ℕ} {ι κ α : Type} in
def POVM [DecidableEq ι] [Fintype α] (M : α → Op ι) :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

end Peres

namespace Peres.Game

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped Kronecker ComplexOrder MatrixOrder in
variable {ρ : Op (Q × Q)} {A B : Q → Op Q} {Y : Op Q} in
abbrev Round := Q × Bool × Bool × Q

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open scoped Kronecker in
variable {n : ℕ} {ρ : Op (Q × Q)} {A B : Q → Op Q} {Y : Op Q} in
def accept (z : Vec n Round) :=
  win (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2.1) (fun i => (z i).2.2.2)

open scoped Kronecker in
variable {n : ℕ} {ρ : Op (Q × Q)} {A B : Q → Op Q} {Y : Op Q} in
/-- Sum over transcripts. Each pair of question strings has probability 6⁻ⁿ. -/
def quantumWin (σ : Op (Vec n Q × Vec n Q))
    (M : Vec n Q → Vec n Bool → Op (Vec n Q)) (N : Vec n Bool → Vec n Q → Op (Vec n Q)) :=
  ∑ z : Vec n Round, born σ
    (M (fun i => (z i).1) (fun i => (z i).2.2.1) ⊗ₖ
     N (fun i => (z i).2.1) (fun i => (z i).2.2.2)) / 6^n * accept z

end Peres.Game

namespace Peres

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Game in
/-- Closed convex hull includes arbitrary shared randomness over response
tables. A deterministic table assigns an answer to every question string. -/
def classicalValues (n : ℕ) : Set ℝ :=
  closedConvexHull ℝ {p | ∃ (A : Vec n Q → Vec n Bool) (B : Vec n Bool → Vec n Q),
    p = classicalWin A B}

end Peres

namespace Peres.Statement

open Game in
/-- **A counterexample to the Peres conjecture.**  A two-qutrit density matrix `ρ`, invariant
under partial transposition, and tests `A`, `B`, `Y` whose statistics have Vértesi–Brunner
score above `265264339939 / 10^15`, so they have no local model; `ρ` is not separable,
and on any number of copies every output of separable operations with postselection, and
every limit of such outputs, has overlap at most `trace / d` with the maximally entangled
state of local dimension `d`. -/
theorem peres_counterexample :
    ∃ (ρ : Op (Q × Q)) (A B : Q → Op Q) (Y : Op Q),
      Density ρ ∧ pt ρ = ρ ∧ Tests A B Y ∧
      (265264339939 : ℝ) / 10^15 < score (experiment A B Y ρ) ∧
      ¬ Local (experiment A B Y ρ) ∧ ¬ Separable ρ ∧
      (∀ n d : ℕ, 0 < d → ∀ σ ∈ attainable (copies n ρ) d, overlap σ ≤ σ.trace.re / d) := by
  sorry

open Game in
/-- A single-round guessing bound for the witness of `peres_counterexample`, for any split of
its statistics into two subnormalised behaviours satisfying the necessary no-signalling
conditions `NS`.  The bound is weak: always guessing "no" already reaches about
0.998439, so it certifies about `2e-4` bits and is not a randomness result. -/
theorem witness_guessing_bound (r s : ℝ) (e f : Data) (hrs : r + s = 1)
    (he : NS r e) (hf : NS s f)
    (hp : e + f = experiment alice bob yes (liftQ Exact.R)) :
    e.2.1 + (s - f.2.1) < 1 - (265264339939 : ℝ) / (2 * 10^15) := by
  sorry

open Game in
/-- Near-perfect separation, for all sufficiently large numbers of copies.
The statement is qualitative: the threshold `N` in the proof grows like
`(2/ε)^(10^9)`. -/
theorem amplified_peres :
    ∃ ρ : Op (Q × Q), Density ρ ∧ pt ρ = ρ ∧ ¬ Separable ρ ∧
      (∀ m d : ℕ, 0 < d → ∀ σ ∈ attainable (copies m ρ) d, overlap σ ≤ σ.trace.re / d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ p ∈ classicalValues n, p < ε) ∧
        Density (copies n ρ) ∧ pt (copies n ρ) = copies n ρ ∧
        ∃ (M : Vec n Q → Vec n Bool → Op (Vec n Q))
          (L : Vec n Bool → Vec n Q → Op (Vec n Q)),
          (∀ x, POVM (M x)) ∧ (∀ y, POVM (L y)) ∧ 1 - ε < quantumWin (copies n ρ) M L := by
  sorry

end Peres.Statement
