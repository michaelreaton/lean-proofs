import Peres.PeresBell

/-!
# A rational two-qutrit witness

Use the basis of Bob's ternary measurement and a corresponding rotation
for Alice. With rows indexed by i the two rotation matrices before division
by √6 are (P,√3 Q,√2) and (-√3 Q,P,√2). After absorbing column factors
into the weights the state and projectors are entirely rational.
The parameters are rounded from an untrusted numerical optimization.
All identities and the strict lower bound are checked here.
-/

namespace Peres.Exact
open Matrix
open scoped Kronecker

def a : ℚ := 918814868 / 10^8
def b : ℚ := 16748305 / 10^8
def c : ℚ := 298419437 / 10^8
def t : ℚ := 31699908 / 10^8

def P : Q → ℚ := ![2,-1,-1]
def D : Q → ℚ := ![0,1,-1]

def V : Matrix (Q × Q) (Fin 4) ℚ := Matrix.of fun ij =>
  let x := P ij.1
  let y := D ij.1
  let z := -D ij.2
  let w := P ij.2
  ![x*z+y*w, a*(x*w+3*y*z)+2*b*x-2*c*w, a*(x*z-y*w)+2*b*y+2*c*z,
    -x*w+3*y*z+4*b*c]

def weights : Fin 4 → ℚ := fun i =>
  ![3*(2*a*a-1),1,3,1] i / (144 * (2*a*a+b*b+c*c+b*b*c*c))

def R : Matrix (Q × Q) (Q × Q) ℚ := V * diagonal weights * Vᵀ

def ax (i j : Q) : ℚ := if i = j then 1 + 2*t else 1-t
def X (i : Q) : Matrix Q Q ℚ := Matrix.of fun j k => ax i j * ax i k / (3+6*t*t)
def Z (i : Q) : Matrix Q Q ℚ := Matrix.of fun j k => if i = j ∧ i = k then 1 else 0
def U : Matrix Q Q ℚ := Matrix.of fun _ _ => 1/3

def prob (M N : Matrix Q Q ℚ) := (R * (M ⊗ₖ N)).trace
def value : ℚ := (∑ i, (prob (X i) U - prob (X i) (Z i))) - 2 * prob 1 U


theorem weights_nn : ∀ i, 0 ≤ weights i := by decide +kernel
theorem trace_R : R.trace = 1 := by decide +kernel
theorem invariant : ∀ i j k l : Q, R (i,l) (k,j) = R (i,j) (k,l) := by decide +kernel
theorem test_X : ∀ i, X i * (X i)ᵀ = X i := by decide +kernel
theorem test_Z : ∀ i, Z i * (Z i)ᵀ = Z i := by decide +kernel
theorem test_U : U * Uᵀ = U := by decide +kernel
theorem complete : ∑ i, Z i = 1 := by decide +kernel
theorem violation : (265264339939 : ℚ) / 10^15 < value := by decide +kernel

end Peres.Exact
