import Mathlib

/-!
# A normalised period-doubling fixed point and its spectrum: statements

A coefficient-space version of the existence and hyperbolicity result of O. E. Lanford III, *A
computer-assisted proof of the Feigenbaum conjectures*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
427–434.  The definitions and the two propositions `LanfordTheorem` and
`LanfordSplittingTheorem` are those of the library files `FeigenbaumLanfordStatement` and
`FeigenbaumSpectrumStatement`, whose headers explain each field.  `Coeff` is `ℓ¹(ℕ, ℝ)`, and a
sequence `a` stands for the even function `fn a x = ∑ a k * ((2/5) * (x² - 1)) ^ k`.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

namespace Feigenbaum.Lanford

open Set Filter Topology in
/-- The coefficient space `ℓ¹(ℕ, ℝ)`. -/
abbrev Coeff : Type := lp (fun _ : ℕ => ℝ) 1

open Set Filter Topology in
/-- The even function of a coefficient sequence: `∑ a k * ((2/5) * (x² - 1)) ^ k`. -/
noncomputable def fn (a : Coeff) (x : ℝ) : ℝ := ∑' k, a k * ((2 / 5) * (x ^ 2 - 1)) ^ k

open Set Filter Topology in
/-- The scaling `λ = -g 1` of the function `g = fn a`. -/
noncomputable def scale (a : Coeff) : ℝ := -(fn a 1)

open Set Filter Topology in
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

open Set Filter Topology in
/-- **Lanford's theorem** (existence, `α`, `δ`, simplicity and hyperbolicity of the Feigenbaum
period-doubling fixed point). -/
def LanfordTheorem : Prop :=
  ∃ (T : Coeff → Coeff) (f : Coeff) (L : Coeff →L[ℝ] Coeff) (v : Coeff) (φ : Coeff →L[ℝ] ℝ)
    (α δ : ℝ), IsLanfordFixedPoint T f L v φ α δ

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The complex coefficient space `ℓ¹(ℕ, ℂ)`, the complexification of `Coeff`. -/
abbrev CoeffC : Type := lp (fun _ : ℕ => ℂ) 1

/-- `LC` is the complexification of `L`: it is complex-linear and bounded (by its type), and it
agrees with `L` on real sequences. -/
def IsComplexificationOf (LC : CoeffC →L[ℂ] CoeffC) (L : Coeff →L[ℝ] Coeff) : Prop :=
  ∀ (a : Coeff) (ac : CoeffC), (∀ n, ac n = ((a n : ℝ) : ℂ)) →
    ∀ n, LC ac n = ((L a n : ℝ) : ℂ)

/-- The invariant splitting `Coeff = ℝ u ⊕ ℝ v ⊕ W` of the derivative `L` of the doubling
operator at the fixed point, and the spectrum of `L`.  See the file header. -/
structure IsLanfordSplitting (L : Coeff →L[ℝ] Coeff) (v : Coeff) (φ : Coeff →L[ℝ] ℝ)
    (α δ : ℝ) (N W : Submodule ℝ Coeff) (u : Coeff) : Prop where
  /-- `N` is the tangent space of the normalised maps. -/
  mem_tangent : ∀ x, x ∈ N ↔ fn x 0 = 0
  /-- `W` is the stable subspace. -/
  mem_stable : ∀ x, x ∈ W ↔ fn x 0 = 0 ∧ φ x = 0
  tangent_closed : IsClosed (N : Set Coeff)
  stable_closed : IsClosed (W : Set Coeff)
  tangent_invariant : ∀ x ∈ N, L x ∈ N
  stable_invariant : ∀ x ∈ W, L x ∈ W
  /-- `N = ℝ v + W`. -/
  tangent_sum : Submodule.span ℝ {v} ⊔ W = N
  /-- `ℝ v ∩ W = 0`. -/
  tangent_inter : Submodule.span ℝ {v} ⊓ W = ⊥
  /-- `u` is an eigenvector for the transverse eigenvalue `α²`. -/
  transverse_eigen : L u = (α ^ 2) • u
  transverse_normalised : fn u 0 = 1
  transverse_dual : φ u = 0
  /-- The invariant topological direct sum `Coeff = ℝ u ⊕ ℝ v ⊕ W`. -/
  splitting : ∃ e : Coeff ≃L[ℝ] ℝ × ℝ × W,
    (∀ x, (e x).1 = fn x 0 ∧ (e x).2.1 = φ x ∧
      ((e x).2.2 : Coeff) = x - fn x 0 • u - φ x • v) ∧
    (∀ (a b : ℝ) (w : W), e.symm (a, b, w) = a • u + b • v + (w : Coeff)) ∧
    (∀ x, (e (L x)).1 = α ^ 2 * (e x).1 ∧ (e (L x)).2.1 = δ * (e x).2.1 ∧
      ((e (L x)).2.2 : Coeff) = L ((e x).2.2 : Coeff))
  /-- The real spectrum of `L`. -/
  spectrum_real : spectrum ℝ L ⊆ {α ^ 2, δ} ∪ Metric.closedBall (0 : ℝ) (4 / 25)
  spectrum_real_mem : α ^ 2 ∈ spectrum ℝ L ∧ δ ∈ spectrum ℝ L
  /-- The complexification of `L` exists. -/
  complexification_exists : ∃ LC : CoeffC →L[ℂ] CoeffC, IsComplexificationOf LC L
  /-- The spectrum of the complexification of `L`. -/
  spectrum_complex : ∀ LC : CoeffC →L[ℂ] CoeffC, IsComplexificationOf LC L →
    spectrum ℂ LC ⊆ {((α ^ 2 : ℝ) : ℂ), (δ : ℂ)} ∪ Metric.closedBall (0 : ℂ) (4 / 25) ∧
      ((α ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ LC ∧ (δ : ℂ) ∈ spectrum ℂ LC

/-- **The splitting and the spectrum at the Feigenbaum fixed point**: every tuple satisfying
Lanford's theorem (`IsLanfordFixedPoint`) has the invariant splitting and the spectrum of
`IsLanfordSplitting`. -/
def LanfordSplittingTheorem : Prop :=
  ∀ (T : Coeff → Coeff) (f : Coeff) (L : Coeff →L[ℝ] Coeff) (v : Coeff) (φ : Coeff →L[ℝ] ℝ)
    (α δ : ℝ), IsLanfordFixedPoint T f L v φ α δ →
      ∃ (N W : Submodule ℝ Coeff) (u : Coeff), IsLanfordSplitting L v φ α δ N W u

end Feigenbaum.Lanford

namespace Feigenbaum.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Set Filter Topology in
/-- **Lanford's theorem.**  The statement of `Feigenbaum/FeigenbaumLanfordStatement.lean`: the
period-doubling operator has a fixed point with Feigenbaum's `α`; it is unimodal with a
nondegenerate maximum; the derivative has the eigenvalue `δ`, which is simple; and apart from
`δ` the linearised operator on the normalised tangent space contracts at the rate `4/25`. -/
theorem lanford_theorem : Lanford.LanfordTheorem := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Set in
/-- **The invariant splitting and the spectrum at the Feigenbaum fixed point.**  The statement
of `Feigenbaum/FeigenbaumSpectrumStatement.lean`. -/
theorem lanford_splitting_theorem : Lanford.LanfordSplittingTheorem := by
  sorry

end Feigenbaum.Statement
