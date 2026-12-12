import Mathlib

/-!
# Universal optimality of the 600-cell: statements

H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math. Soc.
20 (2007), 99–148, Theorem 1.2 and §7, for the regular 600-cell.  The vertices are the standard
unit-radius coordinates: the 8 points `±eᵢ`, the 16 points `(±½, ±½, ±½, ±½)` and the 96 even
permutations of `½(0, ±1, ±φ, ±(φ − 1))`, with `φ = (1 + √5)/2`; they are stored as doubled
coordinates in `ℤ[φ]`.  A competitor is an injective family of 120 unit vectors, the energy sums
over ordered pairs of distinct indices, and the potential is a function of squared distance.

This file contains the definitions and the statement; the proof is in `Solution`.
-/

noncomputable section

namespace SixCell

open Set in
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Cloud := Fin 120 → V

open Set in
def OnSphere (x : Cloud) : Prop := Function.Injective x ∧ ∀ i, ‖x i‖ = 1

open Set in
def energy (f : ℝ → ℝ) (x : Cloud) : ℝ :=
  ∑ i, ∑ j, if j = i then 0 else f (dist (x i) (x j) ^ 2)

open Set in
/-- The usual derivative-sign condition on squared distances in (0,4]. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioc 0 4) ∧ ∀ k : ℕ, ∀ r ∈ Ioo (0 : ℝ) 4,
    DifferentiableAt ℝ (iteratedDeriv k f) r ∧ 0 ≤ (-1 : ℝ)^k * iteratedDeriv k f r

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

def gold : ℝ := (1 + Real.sqrt 5) / 2

end SixCell

namespace SixCell.Coordinates

abbrev Z := ℤ × ℤ
abbrev P := Z × Z × Z × Z

def val (x : Z) : ℝ := x.1 + x.2 * gold

def point (p : P) : V :=
  !₂[val p.1 / 2, val p.2.1 / 2, val p.2.2.1 / 2, val p.2.2.2 / 2]

def axes : List P := [-2,2].flatMap fun a : ℤ =>
  [((a,0),0,0,0), (0,(a,0),0,0), (0,0,(a,0),0), (0,0,0,(a,0))]

def cube : List P :=
  [-1,1].flatMap fun a : ℤ => [-1,1].flatMap fun b : ℤ =>
  [-1,1].flatMap fun c : ℤ => [-1,1].map fun d : ℤ =>
  ((a,0),(b,0),(c,0),(d,0))

def even (a b c d : Z) : List P :=
  [(a,b,c,d), (a,c,d,b), (a,d,b,c),
   (b,a,d,c), (b,d,c,a), (b,c,a,d),
   (c,a,b,d), (c,b,d,a), (c,d,a,b),
   (d,a,c,b), (d,c,b,a), (d,b,a,c)]

def shell : List P :=
  [-1,1].flatMap fun a : ℤ => [-1,1].flatMap fun b : ℤ =>
  [-1,1].flatMap fun c : ℤ => even 0 (a,0) (0,b) (-c,c)

def pts := axes ++ cube ++ shell

end SixCell.Coordinates

namespace SixCell

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Coordinates in
/-- The vertices of the regular 600-cell, at unit circumradius. -/
def vertices : Cloud := fun i => point (pts.get i)

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Set Finset MeasureTheory in
open scoped Interval in
def jet (f : ℝ → ℝ) (k : ℕ) (r : ℝ) := (-1 : ℝ)^k * iteratedDeriv k f r

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Set Filter Topology Metric in
def Strict (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioc 0 4) ∧ ∀ k : ℕ, ∀ r ∈ Ioo (0 : ℝ) 4,
    DifferentiableAt ℝ (iteratedDeriv k f) r ∧ 0 < jet f k r

end SixCell

namespace SixCell.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Set Filter Topology in
/-- Cohn and Kumar, Theorem 1.2 for the regular 600-cell. -/
theorem cohn_kumar :
    OnSphere vertices ∧
    ∀ f : ℝ → ℝ, CompletelyMonotone f → ∀ x : Cloud, OnSphere x →
      energy f vertices ≤ energy f x ∧
      (Strict f → (energy f x = energy f vertices ↔
        ∃ L : V ≃ₗᵢ[ℝ] V, Set.range (fun i => L (vertices i)) = Set.range x)) := by
  sorry

end SixCell.Statement
