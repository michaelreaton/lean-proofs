module

public import Mathlib

@[expose] public section

/-!
# Universal optimality of the 600-cell

Cohn and Kumar, *Universally optimal distribution of points on spheres*,
JAMS 20 (2007), Theorem 1.2 (energy inequality), §7 and Table 2.
Here the competitor is any enumeration without repetition. Each unordered
pair is counted twice. The potential takes **squared** Euclidean distance.

The finite-order statement only uses the signs through order 15. We need
continuity at 4, with no hypothesis at 0, and require differentiability
only in the interior. In particular singular repulsive potentials are allowed.
-/

noncomputable section
open Set

namespace SixCell

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Cloud := Fin 120 → V

def OnSphere (x : Cloud) : Prop := Function.Injective x ∧ ∀ i, ‖x i‖ = 1

def energy (f : ℝ → ℝ) (x : Cloud) : ℝ :=
  ∑ i, ∑ j, if j = i then 0 else f (dist (x i) (x j) ^ 2)

/-- The usual derivative-sign condition on squared distances in (0,4]. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioc 0 4) ∧ ∀ k : ℕ, ∀ r ∈ Ioo (0 : ℝ) 4,
    DifferentiableAt ℝ (iteratedDeriv k f) r ∧ 0 ≤ (-1 : ℝ)^k * iteratedDeriv k f r

def UniversalMinimum (v : Cloud) : Prop :=
  OnSphere v ∧ ∀ f : ℝ → ℝ, CompletelyMonotone f →
    ∀ x : Cloud, OnSphere x → energy f v ≤ energy f x

end SixCell
