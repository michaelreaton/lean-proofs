import Feigenbaum.FeigenbaumLanfordStatement

/-!
# The invariant splitting and the spectrum at the Feigenbaum fixed point: the statement

This file contains only definitions and propositions.  It imports Mathlib and
`Feigenbaum/FeigenbaumLanfordStatement.lean` (which imports only Mathlib).  The proof is
`Feigenbaum.lanford_splitting_theorem` in `Feigenbaum/FeigenbaumSpectrum.lean`.

`LanfordSplittingTheorem` says: for **every** `(T, f, L, v, φ, α, δ)` satisfying
`IsLanfordFixedPoint` (the statement of `Feigenbaum/FeigenbaumLanfordStatement.lean`; one such tuple exists
by `lanford_theorem`), there are closed subspaces `N`, `W` of `Coeff = ℓ¹(ℕ, ℝ)` and a vector `u`
with all the fields of `IsLanfordSplitting`.  In words:

1. `N = {x | fn x 0 = 0}` (the tangent space of the normalised maps) and
   `W = {x | fn x 0 = 0 ∧ φ x = 0}` (the stable subspace) are closed `L`-invariant subspaces,
   and `N = ℝ v ⊕ W` (`tangent_sum`, `tangent_inter`).
2. `u` is an eigenvector of `L` for `α²`, with `fn u 0 = 1` and `φ u = 0`: the second unstable
   direction, transverse to the normalised maps.
3. `splitting`: `x ↦ (fn x 0, φ x, x - fn x 0 • u - φ x • v)` is a continuous linear equivalence
   `Coeff ≃ ℝ × ℝ × W` (continuous inverse `(a, b, w) ↦ a u + b v + w`) which carries `L` to
   `(a, b, w) ↦ (α² a, δ b, L w)`.  This is the invariant topological direct sum
   `Coeff = ℝ u ⊕ ℝ v ⊕ W`, with bounded projections.
4. `spectrum_real`: Mathlib's `spectrum ℝ L` is contained in `{α², δ} ∪ [-4/25, 4/25]` and
   contains `α²` and `δ`.
5. `spectrum_complex`: the same for the complexification.  `CoeffC = ℓ¹(ℕ, ℂ)` is the
   complexification of `Coeff`; `IsComplexificationOf LC L` says that the complex-linear
   bounded operator `LC` on `CoeffC` agrees with `L` on real sequences, which determines it
   (every complex sequence is `a + i b` with `a`, `b` real).  For every such `LC` (one exists:
   `complexification_exists`), `spectrum ℂ LC ⊆ {α², δ} ∪ closedBall 0 (4/25)`, and `α²`, `δ`
   belong to it.

## Which spectrum

`spectrum 𝕜 A` is Mathlib's `spectrum` of an element of a `𝕜`-algebra: the set of `z : 𝕜` such
that `algebraMap z - A` is not a unit.  Here the algebra is `CoeffC →L[ℂ] CoeffC` (resp.
`Coeff →L[ℝ] Coeff`), the Banach algebra of bounded operators, so `z ∉ spectrum` means that
`z - LC` has a bounded two-sided inverse.  This is the spectrum of the bounded operator `LC` on
the complex Banach space `ℓ¹(ℕ, ℂ)` in the usual sense of operator theory, and
`spectrum ℂ LC` is the object a specialist means by "the spectrum of the linearised
renormalisation operator" on this coefficient space.  The real statement `spectrum_real` is
weaker (it sees only real spectral values) and is included for completeness.

## What it does not say

* The spectrum inside the disc of radius `4/25` is not described (numerically the leading
  stable multiplier is `λ² ≈ 0.1596`), and compactness of `L` is not proved.
* The space is the weighted Taylor-coefficient space `ℓ¹`; Lanford's Theorem 3 is stated in a
  sup-norm space of bounded analytic functions.  The comparison of the two spectra is not
  formalised.
-/

namespace Feigenbaum.Lanford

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
