module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp

/-!
# Runaway solutions of the five-variable Selkov model of glycolysis: statements

The mass-action system of Sel'kov (1968), in the corrected form (1)–(5) of Brechmann and Rendall,
*Unbounded solutions of models for glycolysis* (J. Math. Biol. 82 (2021), arXiv:2003.07140), for
substrate `s₁`, product `s₂` and the three enzyme states `x₁`, `x₂`, `e`:

```
s₁' = v₁ - k₁ s₁ x₁ + k₋₁ x₂
s₂' = k₂ x₂ - γ k₃ s₂^γ e + γ k₋₃ x₁ - v₂ s₂
x₁' = -k₁ s₁ x₁ + (k₋₁ + k₂) x₂ + k₃ s₂^γ e - k₋₃ x₁
x₂' = k₁ s₁ x₁ - (k₋₁ + k₂) x₂
e'  = -k₃ s₂^γ e + k₋₃ x₁
```

This file contains the definitions and the statements; the proofs are in `Solution`.  In the
statements about the numerical instance the five functions are called `x, y, b, c, e`.
-/

@[expose] public section

noncomputable section

namespace SelkovRunaway

open Set Filter
open scoped Topology

/-- The seven rate constants of the Selkov network.  `km₁` and `km₃` are the
backward constants `k₋₁` and `k₋₃`. -/
structure Rates where
  v₁ : ℝ
  k₁ : ℝ
  km₁ : ℝ
  k₂ : ℝ
  k₃ : ℝ
  km₃ : ℝ
  v₂ : ℝ

/-- The five functions `s₁, s₂, x₁, x₂, e` solve the Selkov system (1)–(5) on
`[0, ∞)`: at every `t ≥ 0` each has the stated derivative within `[0, ∞)`
(a two-sided derivative for `t > 0`, the right derivative at `t = 0`). -/
structure IsForwardSolution (r : Rates) (γ : ℕ) (s₁ s₂ x₁ x₂ e : ℝ → ℝ) :
    Prop where
  ds₁ : ∀ t, 0 ≤ t → HasDerivWithinAt s₁
    (r.v₁ - r.k₁ * s₁ t * x₁ t + r.km₁ * x₂ t) (Ici 0) t
  ds₂ : ∀ t, 0 ≤ t → HasDerivWithinAt s₂
    (r.k₂ * x₂ t - γ * r.k₃ * s₂ t ^ γ * e t + γ * r.km₃ * x₁ t - r.v₂ * s₂ t)
    (Ici 0) t
  dx₁ : ∀ t, 0 ≤ t → HasDerivWithinAt x₁
    (-(r.k₁ * s₁ t * x₁ t) + (r.km₁ + r.k₂) * x₂ t + r.k₃ * s₂ t ^ γ * e t
      - r.km₃ * x₁ t) (Ici 0) t
  dx₂ : ∀ t, 0 ≤ t → HasDerivWithinAt x₂
    (r.k₁ * s₁ t * x₁ t - (r.km₁ + r.k₂) * x₂ t) (Ici 0) t
  de : ∀ t, 0 ≤ t → HasDerivWithinAt e
    (-(r.k₃ * s₂ t ^ γ * e t) + r.km₃ * x₁ t) (Ici 0) t

/-- The phase space `(s₁, s₂, x₁, x₂, e)` with the maximum norm. -/
abbrev Phase := ℝ × ℝ × ℝ × ℝ × ℝ

/-- The right-hand side of (1)–(5) as a vector field on the phase space. -/
def field (r : Rates) (γ : ℕ) (z : Phase) : Phase :=
  (r.v₁ - r.k₁ * z.1 * z.2.2.1 + r.km₁ * z.2.2.2.1,
   r.k₂ * z.2.2.2.1 - γ * r.k₃ * z.2.1 ^ γ * z.2.2.2.2 + γ * r.km₃ * z.2.2.1
     - r.v₂ * z.2.1,
   -(r.k₁ * z.1 * z.2.2.1) + (r.km₁ + r.k₂) * z.2.2.2.1
     + r.k₃ * z.2.1 ^ γ * z.2.2.2.2 - r.km₃ * z.2.2.1,
   r.k₁ * z.1 * z.2.2.1 - (r.km₁ + r.k₂) * z.2.2.2.1,
   -(r.k₃ * z.2.1 ^ γ * z.2.2.2.2) + r.km₃ * z.2.2.1)

/-- `γ = 2` is used with these rates: `v₁ = 1/4`, all other constants `1`. -/
def instanceRates : Rates where
  v₁ := 1 / 4
  k₁ := 1
  km₁ := 1
  k₂ := 1
  k₃ := 1
  km₃ := 1
  v₂ := 1

namespace Statement

/-- **Runaway in the five-variable Selkov model (self-contained form).**

Consider the Selkov mass-action system with cooperativity `γ = 2`, input
`v₁ = 1/4`, all other rate constants `1`, written for `x = s₁` (substrate),
`y = s₂` (product), `b = x₁`, `c = x₂`, `e` (enzyme states).  Take any initial
values with `y₀, b₀, c₀ > 0`, total enzyme `e₀ + b₀ + c₀ = 1`, `x₀ ≥ 100`,
`x₀² (b₀ + c₀ - b₀/(2x₀)) ≤ 1` and `x₀² y₀ ≤ 4`.  Then there are functions
`x, y, b, c, e : ℝ → ℝ` with these initial values such that

* at every `t ≥ 0` each has, within `[0, ∞)`, the derivative given by the
  five equations;
* for every `t ≥ 0` all of `y, b, c, e` are positive, the enzyme total is `1`,
  and the three inequalities defining the region still hold;
* `|x(t) - (x₀ + t/4)| ≤ 1/10` for every `t ≥ 0`; in particular `x → ∞`,
  `x(t)/t → 1/4` and the right-hand side of the `x` equation tends to `1/4`;
* `y, b, c → 0` and `e → 1`;
* any other five functions that satisfy the same five differential equations
  on `[0, ∞)` and have the same initial values agree with them for all
  `t ≥ 0`. -/
theorem instance_runaway
    (x₀ y₀ b₀ c₀ e₀ : ℝ) (hx₀ : 100 ≤ x₀) (hy₀ : 0 < y₀) (hb₀ : 0 < b₀)
    (hc₀ : 0 < c₀) (hE : e₀ + b₀ + c₀ = 1)
    (hH : x₀ ^ 2 * (b₀ + c₀ - b₀ / (2 * x₀)) ≤ 1) (hY : x₀ ^ 2 * y₀ ≤ 4) :
    ∃ x y b c e : ℝ → ℝ,
      (x 0 = x₀ ∧ y 0 = y₀ ∧ b 0 = b₀ ∧ c 0 = c₀ ∧ e 0 = e₀) ∧
      (∀ t, 0 ≤ t →
        HasDerivWithinAt x (1 / 4 - x t * b t + c t) (Ici 0) t ∧
        HasDerivWithinAt y (c t - 2 * y t ^ 2 * e t + 2 * b t - y t) (Ici 0) t ∧
        HasDerivWithinAt b (-(x t * b t) + 2 * c t + y t ^ 2 * e t - b t)
          (Ici 0) t ∧
        HasDerivWithinAt c (x t * b t - 2 * c t) (Ici 0) t ∧
        HasDerivWithinAt e (-(y t ^ 2 * e t) + b t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → 0 < y t ∧ 0 < b t ∧ 0 < c t ∧ 0 < e t ∧
        e t + b t + c t = 1 ∧ 100 ≤ x t ∧
        x t ^ 2 * (b t + c t - b t / (2 * x t)) ≤ 1 ∧ x t ^ 2 * y t ≤ 4) ∧
      (∀ t, 0 ≤ t → |x t - (x₀ + t / 4)| ≤ 1 / 10) ∧
      Tendsto x atTop atTop ∧
      Tendsto (fun t ↦ x t / t) atTop (𝓝 (1 / 4)) ∧
      Tendsto (fun t ↦ 1 / 4 - x t * b t + c t) atTop (𝓝 (1 / 4)) ∧
      Tendsto y atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 1) ∧
      ∀ x' y' b' c' e' : ℝ → ℝ,
        (x' 0 = x₀ ∧ y' 0 = y₀ ∧ b' 0 = b₀ ∧ c' 0 = c₀ ∧ e' 0 = e₀) →
        (∀ t, 0 ≤ t →
          HasDerivWithinAt x' (1 / 4 - x' t * b' t + c' t) (Ici 0) t ∧
          HasDerivWithinAt y' (c' t - 2 * y' t ^ 2 * e' t + 2 * b' t - y' t)
            (Ici 0) t ∧
          HasDerivWithinAt b' (-(x' t * b' t) + 2 * c' t + y' t ^ 2 * e' t - b' t)
            (Ici 0) t ∧
          HasDerivWithinAt c' (x' t * b' t - 2 * c' t) (Ici 0) t ∧
          HasDerivWithinAt e' (-(y' t ^ 2 * e' t) + b' t) (Ici 0) t) →
        ∀ t, 0 ≤ t →
          x' t = x t ∧ y' t = y t ∧ b' t = b t ∧ c' t = c t ∧ e' t = e t := by
  sorry

/-- The initial conditions of `instance_runaway` (with `e = 1 - b - c`) contain a nonempty
open set of `(x, y, b, c)`-space. -/
theorem instance_open_set :
    ∃ U : Set (ℝ × ℝ × ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, 100 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
        p.1 ^ 2 * (p.2.2.1 + p.2.2.2 - p.2.2.1 / (2 * p.1)) ≤ 1 ∧
        p.1 ^ 2 * p.2.1 ≤ 4 := by
  sorry

/-- At the same rate constants the system has a positive steady state with
total enzyme `1`: `(s₁, s₂, x₁, x₂, e) = (34/3, 1/4, 3/68, 1/4, 12/17)`.  So
the runaway solutions are not caused by the absence of an equilibrium. -/
theorem instance_steadyState :
    field instanceRates 2 (34 / 3, 1 / 4, 3 / 68, 1 / 4, 12 / 17) = 0 ∧
      (12 / 17 + 3 / 68 + 1 / 4 : ℝ) = 1 := by
  sorry

/-- **Runaway in the five-variable Selkov model for general rate constants.**

Let all seven rate constants be positive, let `γ ≥ 2` be a natural number and
`E > 0` the total enzyme, and suppose `k₁ v₁ < k₋₃ (k₋₁ + k₂)`.  Then there
are positive constants `θ, g, w, X` such that for all initial values with
`s₁(0) > X`, `s₂(0), x₁(0), x₂(0) > 0`, `e(0) + x₁(0) + x₂(0) = E`,
`s₁ (x₁ + x₂) - θ x₁ ≤ g` and `s₁ s₂ ≤ w` at time `0`, the system (1)–(5) has
a solution on `[0, ∞)` which

* stays positive, keeps the enzyme total `E`, and keeps the three
  inequalities;
* satisfies `s₁(0) + v₁ t / 2 ≤ s₁(t)` and
  `s₁(t) + x₂(t) ≤ s₁(0) + x₂(0) + v₁ t`, so that `s₁ → ∞`;
* has `s₂, x₁, x₂ → 0` and `e → E`;
* is the only solution with these initial values. -/
theorem runaway_general (r : Rates) (hv₁ : 0 < r.v₁) (hk₁ : 0 < r.k₁)
    (hkm₁ : 0 < r.km₁) (hk₂ : 0 < r.k₂) (hk₃ : 0 < r.k₃) (hkm₃ : 0 < r.km₃)
    (hv₂ : 0 < r.v₂) (γ : ℕ) (hγ : 2 ≤ γ) (E : ℝ) (hE : 0 < E)
    (hq : r.k₁ * r.v₁ < r.km₃ * (r.km₁ + r.k₂)) :
    ∃ θ g w X : ℝ, 0 < θ ∧ 0 < g ∧ 0 < w ∧ 0 < X ∧
      ∀ x₀ y₀ b₀ c₀ e₀ : ℝ, X < x₀ → 0 < y₀ → 0 < b₀ → 0 < c₀ →
        e₀ + b₀ + c₀ = E → x₀ * (b₀ + c₀) - θ * b₀ ≤ g → x₀ * y₀ ≤ w →
        ∃ s₁ s₂ x₁ x₂ e : ℝ → ℝ,
          (s₁ 0 = x₀ ∧ s₂ 0 = y₀ ∧ x₁ 0 = b₀ ∧ x₂ 0 = c₀ ∧ e 0 = e₀) ∧
          IsForwardSolution r γ s₁ s₂ x₁ x₂ e ∧
          (∀ t, 0 ≤ t → 0 < s₂ t ∧ 0 < x₁ t ∧ 0 < x₂ t ∧ 0 < e t ∧
            e t + x₁ t + x₂ t = E ∧ X < s₁ t ∧
            s₁ t * (x₁ t + x₂ t) - θ * x₁ t ≤ g ∧ s₁ t * s₂ t ≤ w) ∧
          (∀ t, 0 ≤ t → x₀ + r.v₁ / 2 * t ≤ s₁ t ∧
            s₁ t + x₂ t ≤ x₀ + c₀ + r.v₁ * t) ∧
          Tendsto s₁ atTop atTop ∧ Tendsto s₂ atTop (𝓝 0) ∧
          Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0) ∧
          Tendsto e atTop (𝓝 E) ∧
          ∀ s₁' s₂' x₁' x₂' e' : ℝ → ℝ,
            (s₁' 0 = x₀ ∧ s₂' 0 = y₀ ∧ x₁' 0 = b₀ ∧ x₂' 0 = c₀ ∧ e' 0 = e₀) →
            IsForwardSolution r γ s₁' s₂' x₁' x₂' e' →
            ∀ t, 0 ≤ t → s₁' t = s₁ t ∧ s₂' t = s₂ t ∧ x₁' t = x₁ t ∧
              x₂' t = x₂ t ∧ e' t = e t := by
  sorry

/-- **The open question, for general rate constants.**  If all rate constants
are positive, `γ ≥ 2` is a natural number, `E > 0` and
`k₁ v₁ < k₋₃ (k₋₁ + k₂)`, then the
five-variable Selkov system has a solution on `[0, ∞)` with positive
concentrations and total enzyme `E` whose substrate concentration tends to
infinity (while the product and both active enzyme forms tend to zero). -/
theorem exists_unbounded_positive_solution (r : Rates) (hv₁ : 0 < r.v₁)
    (hk₁ : 0 < r.k₁) (hkm₁ : 0 < r.km₁) (hk₂ : 0 < r.k₂) (hk₃ : 0 < r.k₃)
    (hkm₃ : 0 < r.km₃) (hv₂ : 0 < r.v₂) (γ : ℕ) (hγ : 2 ≤ γ) (E : ℝ)
    (hE : 0 < E) (hq : r.k₁ * r.v₁ < r.km₃ * (r.km₁ + r.k₂)) :
    ∃ s₁ s₂ x₁ x₂ e : ℝ → ℝ,
      IsForwardSolution r γ s₁ s₂ x₁ x₂ e ∧
      (∀ t, 0 ≤ t → 0 < s₁ t ∧ 0 < s₂ t ∧ 0 < x₁ t ∧ 0 < x₂ t ∧ 0 < e t ∧
        e t + x₁ t + x₂ t = E) ∧
      Tendsto s₁ atTop atTop ∧ Tendsto s₂ atTop (𝓝 0) ∧
      Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 E) := by
  sorry

/-- **Supply larger than the maximal turnover.**  If `k₂ ≥ 0` and `v₁ > k₂ E`, where `E`
is the total enzyme, then the substrate concentration of every solution with
non-negative enzyme concentrations `x₁`, `e` tends to infinity.  This holds
for every natural number `γ`, and no condition on the other rate constants is
used. -/
theorem unbounded_of_supply_gt {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e : ℝ → ℝ} (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    (hk₂ : 0 ≤ r.k₂) (hnn : ∀ t, 0 ≤ t → 0 ≤ x₁ t ∧ 0 ≤ e t)
    (hsupply : r.k₂ * (e 0 + x₁ 0 + x₂ 0) < r.v₁) :
    Tendsto s₁ atTop atTop := by
  sorry

/-- **Uniqueness.**  Two solutions on `[0, ∞)` of the same system (the same rate constants
and the same `γ`) with the same five initial values agree at every `t ≥ 0`. -/
theorem solution_unique {r : Rates} {γ : ℕ}
    {s₁ s₂ x₁ x₂ e s₁' s₂' x₁' x₂' e' : ℝ → ℝ}
    (h : IsForwardSolution r γ s₁ s₂ x₁ x₂ e)
    (h' : IsForwardSolution r γ s₁' s₂' x₁' x₂' e')
    (h₁ : s₁ 0 = s₁' 0) (h₂ : s₂ 0 = s₂' 0) (h₃ : x₁ 0 = x₁' 0)
    (h₄ : x₂ 0 = x₂' 0) (h₅ : e 0 = e' 0) {t : ℝ} (ht : 0 ≤ t) :
    s₁ t = s₁' t ∧ s₂ t = s₂' t ∧ x₁ t = x₁' t ∧ x₂ t = x₂' t ∧ e t = e' t := by
  sorry

end Statement

end SelkovRunaway
