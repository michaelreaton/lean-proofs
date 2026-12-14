import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Bell nonlocality from bound entanglement

Vértesi and Brunner, Nature Communications 5, 5297 (2014), arXiv:1405.4502.
In (4) use completeness to eliminate Alice's marginal and interchange
Alice's first two settings. This gives the symmetric functional below.
The two agree on no-signalling behaviours only (the elimination uses that
Alice's marginal does not depend on Bob's setting); local and quantum
behaviours are no-signalling, so the inequality and its violation carry over.

Alice has three binary tests. Bob chooses a three-outcome measurement or
a binary test. Only four groups of probabilities enter the inequality:
Bob's ternary distribution, his yes probability, the three joint yes
probabilities, and the three coincidences of Alice yes on x and Bob x.
We project the local set onto exactly those coordinates.
-/

noncomputable section
namespace Peres
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

abbrev Q := Fin 3
abbrev Op (ι : Type) := Matrix ι ι ℂ
abbrev Data := (Q → ℝ) × ℝ × (Q → ℝ) × (Q → ℝ)

def score : Data →ₗ[ℝ] ℝ where
  toFun p := (∑ x, (p.2.2.1 x - p.2.2.2 x)) - 2 * p.2.1
  map_add' p q := by simp [Fin.sum_univ_succ]; ring
  map_smul' r p := by simp [Fin.sum_univ_succ]; ring

/-- All stochastic responses conditioned on a single hidden variable. -/
def products : Set Data :=
  {p | ∃ (a q : Q → ℝ) (y : ℝ), (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
    p = (q, y, fun i => a i * y, fun i => a i * q i)}

/-- Includes arbitrary mixtures and limits of local strategies. -/
def Local (p : Data) := p ∈ closedConvexHull ℝ products

theorem bell {p : Data} (hp : Local p) : score p ≤ 0 := by
  refine closedConvexHull_min (t := {w | score w ≤ 0}) ?_
    (convex_halfSpace_le score.isLinear 0)
    (isClosed_le score.continuous_of_finiteDimensional continuous_const) hp
  rintro _ ⟨a, q, y, ha, hq, hsum, hy, rfl⟩
  change (∑ i, (a i * y - a i * q i)) - 2 * y ≤ 0
  apply sub_nonpos.mpr
  calc
    _ ≤ ∑ i, (y - y * q i) := by
      apply Finset.sum_le_sum
      intro i _
      have hqi : q i ≤ 1 := hsum ▸ Finset.single_le_sum (f := q)
        (fun j _ => hq j) (Finset.mem_univ i)
      nlinarith [mul_nonneg (sub_nonneg.mpr (ha i).2)
          (mul_nonneg hy.1 (sub_nonneg.mpr hqi)),
        mul_nonneg (ha i).1 (mul_nonneg (hq i) (sub_nonneg.mpr hy.2))]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; simp [Q]; ring

/-- Necessary conditions for subnormalized no-signalling statistics of mass m.
For each x the joint yes probability is at most Bob's yes probability.
The difference of joint probabilities is at most the mass of Bob not x
(by the common Alice marginal). These relaxations suffice even if Eve
chooses a different no-signalling box for each value of her guess. -/
def NS (m : ℝ) (p : Data) : Prop :=
  ∑ i, p.1 i = m ∧ 0 ≤ p.2.1 ∧ ∀ i, p.2.2.1 i - p.2.2.2 i ≤ p.2.1 ∧
    p.2.2.1 i - p.2.2.2 i ≤ m - p.1 i

theorem randomness {p e f : Data} {r s : ℝ} (he : NS r e) (hf : NS s f)
    (h : e + f = p) :
    e.2.1 + (s - f.2.1) ≤ r + s - score p / 2 := by
  have h₁ : score e ≤ 2 * (r - e.2.1) := by
    have w := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he.2.2 i).2)
    rw [Finset.sum_sub_distrib (f := fun _ => r), he.1] at w
    change (∑ i, (e.2.2.1 i - e.2.2.2 i)) - 2 * e.2.1 ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Q, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at w
    linarith
  have h₂ : score f ≤ f.2.1 := by
    have w := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hf.2.2 i).1)
    change (∑ i, (f.2.2.1 i - f.2.2.2 i)) - 2 * f.2.1 ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Q, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at w
    linarith
  rw [← h, map_add]
  have h₃ : 0 ≤ f.2.1 := by
    -- This condition is supplied by the probability interpretation.
    exact hf.2.1
  linarith

def Density {ι : Type} [Fintype ι] (ρ : Op ι) := ρ.PosSemidef ∧ ρ.trace = 1

def Effect (A : Op Q) := A.PosSemidef ∧ (1 - A).PosSemidef

def Tests (A B : Q → Op Q) (Y : Op Q) :=
  (∀ i, Effect (A i)) ∧ (∀ i, (B i).PosSemidef) ∧ (∑ i, B i) = 1 ∧ Effect Y

def born {ι : Type} [Fintype ι] (ρ M : Op ι) := (ρ * M).trace.re

def experiment (A B : Q → Op Q) (Y : Op Q) : Op (Q × Q) →ₗ[ℝ] Data where
  toFun ρ := (fun i => born ρ ((1 : Op Q) ⊗ₖ B i), born ρ ((1 : Op Q) ⊗ₖ Y),
    fun i => born ρ (A i ⊗ₖ Y), fun i => born ρ (A i ⊗ₖ B i))
  map_add' ρ σ := by ext <;> simp [born, add_mul]
  map_smul' r ρ := by ext <;> simp [born, Complex.real_smul]

def Separable (ρ : Op (Q × Q)) :=
  ρ ∈ closedConvexHull ℝ {w | ∃ σ τ : Op Q, Density σ ∧ Density τ ∧ w = σ ⊗ₖ τ}

theorem born_nn {ι : Type} [Fintype ι] [DecidableEq ι] {ρ M : Op ι}
    (h : ρ.PosSemidef) (hm : M.PosSemidef) : 0 ≤ born ρ M := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  unfold born
  rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same L).trace_nonneg).1

theorem born_mem {ρ M : Op Q} (h : Density ρ) (hm : Effect M) :
    born ρ M ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨born_nn h.1 hm.1, ?_⟩
  have w := born_nn h.1 hm.2
  simpa [born, mul_sub, h.2, sub_nonneg] using w

theorem separable_local {A B : Q → Op Q} {Y : Op Q} (t : Tests A B Y)
    {ρ : Op (Q × Q)} (h : Separable ρ) : Local (experiment A B Y ρ) := by
  refine closedConvexHull_min (t := experiment A B Y ⁻¹' closedConvexHull ℝ products)
    ?_ (convex_closedConvexHull.linear_preimage _)
    (isClosed_closedConvexHull.preimage
      (experiment A B Y).continuous_of_finiteDimensional) h
  rintro _ ⟨σ, τ, hs, ht, rfl⟩
  refine Set.mem_preimage.mpr (subset_closedConvexHull ?_)
  refine ⟨fun i => born σ (A i), fun i => born τ (B i), born τ Y,
    fun i => born_mem hs (t.1 i), fun i => born_nn ht.1 (t.2.1 i), ?_,
    born_mem ht t.2.2.2, ?_⟩
  · simp only [born, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, t.2.2.1,
      mul_one, ht.2, Complex.one_re]
  · have hi (i) : (σ * A i).trace.im = 0 :=
      (Complex.conj_eq_iff_im.mp (by
        change star (σ * A i).trace = (σ * A i).trace
        rw [← trace_conjTranspose, conjTranspose_mul, hs.1.isHermitian.eq,
          (t.1 i).1.isHermitian.eq, trace_mul_comm]))
    ext <;> simp [experiment, born, ← mul_kronecker_mul, trace_kronecker,
      hs.2, Complex.mul_re, hi]

end Peres
