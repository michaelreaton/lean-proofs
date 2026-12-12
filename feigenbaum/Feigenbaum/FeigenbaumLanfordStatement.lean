import Mathlib

/-!
# Lanford's theorem on the Feigenbaum fixed point: the statement

This file contains only definitions and one proposition, `LanfordTheorem`.  It imports nothing
but Mathlib.  The proof is `Feigenbaum.lanford_theorem` in
`Feigenbaum/FeigenbaumLanford.lean`.

## The setting

* `Coeff` is the Banach space `ℓ¹(ℕ, ℝ)`.
* A sequence `a : Coeff` stands for the even function
  `fn a x = ∑ a k * ((2/5) * (x² - 1)) ^ k`,
  a power series in `x²` about `x² = 1` with radius at least `5/2`; it converges absolutely
  for `x² ≤ 7/2` and is real-analytic for `x² < 7/2`, in particular near `[-1, 1]`.
  On that convergence domain `a ↦ fn a x` is linear, and `a ↦ fn a` restricted to `[-1, 1]`
  is injective (`faithful` below), so `Coeff` is a Banach space of even analytic functions.
  Outside the convergence domain `fn a x` is Lean's `tsum`, which is `0` for a divergent
  series, so linearity fails there: at `x = √6` the sequences `a n = 2⁻ⁿ` and `e₀ - a` both
  give divergent series (value `0`) while `fn e₀ x = 1`.  Nothing below evaluates `fn`
  outside `x² ≤ 7/2`.
* `scale a = -(fn a 1)` is the number usually called `λ`.
* The period-doubling (renormalisation) operator sends an even map `g` with `g 0 = 1` to
  `x ↦ -(1/λ) g (g (λ x))`, `λ = -g 1`.

## What `LanfordTheorem` says

There are a map `T : Coeff → Coeff`, a point `f`, a bounded operator `L`, a vector `v`, a bounded
functional `φ` and reals `α`, `δ` such that all fields of `IsLanfordFixedPoint` hold.  In words:

1. **`T` is the doubling operator near `f`** (`doubling`), and `f` is a fixed point (`fixed`).
   By `faithful`, `doubling` determines `T` on a neighbourhood of `f`, so its Fréchet
   derivative `L` at `f` (`differentiable`) is the derivative of the doubling operator.
2. **The fixed point** `g = fn f` is even, analytic near `[-1,1]`, maps `[-1,1]` into itself,
   has `g 0 = 1`, and satisfies `g x = -α g (g (x / α))` with `α = -1 / g 1`,
   `|α - 2.502907875095892822| ≤ 10⁻¹⁸` (Feigenbaum's second constant).
3. **Unimodality**: `g` is strictly decreasing on `[0,1]` (so strictly increasing on `[-1,0]`
   by evenness), with a nondegenerate maximum at `0`: `g''(0) < 0`, and
   `g x ≤ 1 - (4/5) x²` on `[-1,1]`.
4. **The normalisation direction.**  The doubling operator preserves the normalisation
   `g 0 = 1` (`normalisation_invariant`), and `fn (L x) 0 = α² * fn x 0` for all `x`
   (`normalisation_direction`).  So on the whole space `L` has the second unstable value
   `α² ≈ 6.2645`, in the direction transverse to the hyperplane of normalised maps; the tangent
   space of normalised maps, `N = {x | fn x 0 = 0}`, is `L`-invariant, and `L` restricted to `N`
   is the linearised renormalisation operator.
5. **`δ`**: `L v = δ • v` with `v ≠ 0`, `v ∈ N`, and `|δ - 4.669201609103| ≤ 2.5·10⁻¹²`
   (Feigenbaum's first constant).  The eigenfunction `fn v` is a nonzero even analytic function.
6. **Hyperbolicity.**  `φ` is a left eigenfunctional (`φ ∘ L = δ • φ`, `φ v = 1`), so
   `W = {x ∈ N | φ x = 0}` is a closed `L`-invariant complement of the line `ℝ v` in `N`
   (every `x ∈ N` is `φ x • v + (x - φ x • v)`), and on `W` the powers of `L` contract:
   `‖Lⁿ x‖ ≤ 3·10⁸ · (4/25)ⁿ · ‖x‖` (`contraction`).  Thus `L|N` has exactly one unstable
   direction, with eigenvalue `δ`, and the rest of its spectrum lies in the disc of radius
   `4/25 = 0.16`.  (Numerics, not a theorem here: the leading stable multiplier is computed to
   be `λ² = 0.15963…`, so `4/25` is close to sharp; the exact spectral radius on `W` is not
   part of the formal result.  The constant `3·10⁸` is not optimised.)
7. **Consequences, stated for convenience** (they follow from 4–6): `δ` is an algebraically
   simple eigenvalue of `L` on the whole space (`simple`: every generalised eigenvector is a
   multiple of `v`); and every eigenvalue `z` of the complexification of `L` other than `α²` and
   `δ` has `|z| ≤ 4/25` (`eigenvalues`: a complex eigenvector is written `x + i y`).

## What it does not say

* Nothing about one-parameter families of maps: that `δ` is the limiting ratio of successive
  period-doubling parameters (universality) needs the stable and unstable manifolds of `T` at
  `f` and a transversality argument.  That is not proved here.
* The spectrum is described through the invariant splitting and through eigenvalues, not as a
  statement about Mathlib's `spectrum` of `L` or of its complexification.  The splitting implies
  it (spectral radius formula on `W`), but that deduction is not formalised.
* No uniqueness of the fixed point is claimed, and nothing about maps outside a neighbourhood
  of `f` in `Coeff`.
-/

namespace Feigenbaum.Lanford

open Set Filter Topology

/-- The coefficient space `ℓ¹(ℕ, ℝ)`. -/
abbrev Coeff : Type := lp (fun _ : ℕ => ℝ) 1

/-- The even function of a coefficient sequence: `∑ a k * ((2/5) * (x² - 1)) ^ k`. -/
noncomputable def fn (a : Coeff) (x : ℝ) : ℝ := ∑' k, a k * ((2 / 5) * (x ^ 2 - 1)) ^ k

/-- The scaling `λ = -g 1` of the function `g = fn a`. -/
noncomputable def scale (a : Coeff) : ℝ := -(fn a 1)

/-- The conclusion of Lanford's theorem for the doubling operator `T`, its fixed point `f`, the
derivative `L` at `f`, the unstable eigenvector `v`, the left eigenfunctional `φ`, and the
Feigenbaum constants `α`, `δ`.  See the file header for a reading guide. -/
structure IsLanfordFixedPoint (T : Coeff → Coeff) (f : Coeff) (L : Coeff →L[ℝ] Coeff) (v : Coeff)
    (φ : Coeff →L[ℝ] ℝ) (α δ : ℝ) : Prop where
  /-- A coefficient sequence is determined by its function on `[-1,1]`. -/
  faithful : ∀ a b : Coeff, (∀ x ∈ Icc (-1 : ℝ) 1, fn a x = fn b x) → a = b
  /-- Near `f`, `T` is the period-doubling operator `g ↦ -(1/λ) g ∘ g (λ ·)`, `λ = -g 1`. -/
  doubling : ∀ᶠ h in 𝓝 f, ∀ x ∈ Icc (-1 : ℝ) 1,
    fn (T h) x = -(scale h)⁻¹ * fn h (fn h (scale h * x))
  /-- `f` is a fixed point. -/
  fixed : T f = f
  /-- The fixed point is analytic near `[-1,1]`. -/
  analytic : AnalyticOnNhd ℝ (fn f) (Icc (-1) 1)
  /-- The fixed point is even. -/
  even : ∀ x, fn f (-x) = fn f x
  /-- The fixed point maps `[-1,1]` into itself. -/
  maps_to : ∀ x ∈ Icc (-1 : ℝ) 1, fn f x ∈ Icc (-1 : ℝ) 1
  /-- The fixed point is normalised. -/
  normalised : fn f 0 = 1
  /-- `α = 1/λ = -1 / g 1`. -/
  alpha_eq : α = (scale f)⁻¹
  /-- Feigenbaum's second constant, to within `10⁻¹⁸`. -/
  alpha_enclosure : |α - 2502907875095892822 / 10 ^ 18| ≤ 1 / 10 ^ 18
  /-- The Cvitanović–Feigenbaum functional equation. -/
  functional_equation : ∀ x ∈ Icc (-1 : ℝ) 1, fn f x = -α * fn f (fn f (x / α))
  /-- The fixed point is strictly decreasing on `[0,1]` (unimodal, since it is even). -/
  strictAnti : StrictAntiOn (fn f) (Icc 0 1)
  /-- The critical point `0` is a nondegenerate maximum. -/
  quadratic_max : deriv (deriv (fn f)) 0 < 0
  /-- The fixed point lies below a parabola with vertex at its maximum. -/
  below_parabola : ∀ x ∈ Icc (-1 : ℝ) 1, fn f x ≤ 1 - 4 / 5 * x ^ 2
  /-- `L` is the Fréchet derivative of `T` at `f`. -/
  differentiable : HasFDerivAt T L f
  /-- The doubling operator preserves the normalisation `g 0 = 1`. -/
  normalisation_invariant : ∀ᶠ h in 𝓝 f, fn h 0 = 1 → fn (T h) 0 = 1
  /-- The value at `0` is multiplied by `α²` under `L`: the second unstable value of `L` on the
  whole space, and the invariance of the normalised tangent space `{x | fn x 0 = 0}`. -/
  normalisation_direction : ∀ x, fn (L x) 0 = α ^ 2 * fn x 0
  /-- The unstable eigenvector is not zero. -/
  eigenvector_ne : v ≠ 0
  /-- The unstable eigenvector is tangent to the normalised maps. -/
  eigenvector_tangent : fn v 0 = 0
  /-- `v` is an eigenvector of `L` with eigenvalue `δ`. -/
  eigen : L v = δ • v
  /-- Feigenbaum's first constant, to within `2.5·10⁻¹²`. -/
  delta_enclosure : |δ - 4669201609103 / 10 ^ 12| ≤ 25 / 10 ^ 13
  /-- The eigenfunction is analytic near `[-1,1]`. -/
  eigenfunction_analytic : AnalyticOnNhd ℝ (fn v) (Icc (-1) 1)
  /-- The eigenfunction is even. -/
  eigenfunction_even : ∀ x, fn v (-x) = fn v x
  /-- The eigenfunction is not the zero function. -/
  eigenfunction_ne : ∃ x ∈ Icc (-1 : ℝ) 1, fn v x ≠ 0
  /-- `φ` is a left eigenfunctional of `L` for `δ`. -/
  dual_eigen : ∀ x, φ (L x) = δ * φ x
  /-- `φ` is normalised on `v`. -/
  dual_normalised : φ v = 1
  /-- **Hyperbolicity.**  On the invariant complement `{x | fn x 0 = 0 ∧ φ x = 0}` of `ℝ v` in
  the normalised tangent space, the powers of `L` contract at the rate `4/25`. -/
  contraction : ∀ x, fn x 0 = 0 → φ x = 0 → ∀ n : ℕ,
    ‖(L ^ n) x‖ ≤ 3 * 10 ^ 8 * (4 / 25) ^ n * ‖x‖
  /-- `δ` is an algebraically simple eigenvalue of `L`. -/
  simple : ∀ (m : ℕ) (x : Coeff),
    ((L - δ • ContinuousLinearMap.id ℝ Coeff) ^ m) x = 0 → x = φ x • v
  /-- Every eigenvalue `z` of the complexification of `L` (eigenvector `x + i y`) is `α²`, `δ`,
  or has modulus at most `4/25`. -/
  eigenvalues : ∀ (z : ℂ) (x y : Coeff), (x ≠ 0 ∨ y ≠ 0) → L x = z.re • x - z.im • y →
    L y = z.im • x + z.re • y → z = ((α ^ 2 : ℝ) : ℂ) ∨ z = (δ : ℂ) ∨ ‖z‖ ≤ 4 / 25

/-- **Lanford's theorem** (existence, `α`, `δ`, simplicity and hyperbolicity of the Feigenbaum
period-doubling fixed point). -/
def LanfordTheorem : Prop :=
  ∃ (T : Coeff → Coeff) (f : Coeff) (L : Coeff →L[ℝ] Coeff) (v : Coeff) (φ : Coeff →L[ℝ] ℝ)
    (α δ : ℝ), IsLanfordFixedPoint T f L v φ α δ

end Feigenbaum.Lanford
