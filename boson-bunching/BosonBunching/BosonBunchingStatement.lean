import Mathlib

/-!
# Three non-orthogonal sets of photons can bunch anomalously — frozen statement

Source: L. Pioge, L. Novo, N. J. Cerf, *Limits of multimode bunching for boson sampling
validation: anomalous bunching induced by time delays*, arXiv:2601.13792v1 (20 Jan 2026).

## What the paper says (equation numbers of v1)

* §II.A, Fig. 1: `n` single photons enter the first `n` input modes of an `m`-mode linear
  interferometer `U`; the photon in input mode `i` carries the pure internal state `|ϕᵢ⟩`;
  `U` acts on spatial modes only, (1).
* (2) `P_κ = perm (H ⊙ S)` is the probability that all `n` photons are detected in the
  subset `κ` of output modes, `⊙` the entrywise (Hadamard) product.
* (3) `H_{i,j} = ∑_{k ∈ κ} U*_{k,i} U_{k,j}` (`*` = complex conjugate).
* (4) `S_{i,j} = ⟨ϕᵢ|ϕⱼ⟩`, the distinguishability (Gram) matrix of the internal states.
* §II.B, below (6): for perfectly indistinguishable photons `S = E` (all ones) and
  `perm (H ⊙ E) = perm H`.
* (13) is the inequality `perm (H ⊙ S) ≤ perm (H)` "for any matrix `H`" that a
  distinguishability model `S` is asked to satisfy (§III.B, first paragraph): a model
  satisfying (13) can never bunch more than fully indistinguishable photons in the same
  interferometer and output set.
* §III.B.5, (22)–(24): two sets of fully indistinguishable photons (states `|χ⟩`, `|η⟩`)
  satisfy (13); Appendix B.2 proves it via `∂ perm (H ⊙ S(x)) / ∂x ≥ 0`.
* §III.B.5, paragraph after (24): "it is natural to ask whether the generalization to three
  non-orthogonal sets of fully indistinguishable particles {|χ⟩…|χ⟩, |η⟩…|η⟩, |µ⟩…|µ⟩} may
  also satisfy inequality (13) … leaving this scenario as an open question."
  §V repeats: "Can it [anomalous bunching] arise with only three non-orthogonal sets of
  fully indistinguishable photons?"

## The three reading points, settled against that text

(a) The probability is `perm (H ⊙ S)` with `H` exactly as in (3) (conjugate on the
    *first* index) and `S` exactly as in (4) (bra on the first index, so `S` is
    conjugate-linear in the first state). No transpose or extra conjugate appears; the
    definitions below copy (2)–(4) literally, with Mathlib's
    `Matrix.permanent M = ∑ σ, ∏ i, M (σ i) i` (transpose-invariant).
(b) "Violating (13)" for a given `S` means exhibiting one `H` of the form (3) with
    `perm (H ⊙ S) > perm H`; by (2) and the remark after (6) this is the same as a
    bunching probability strictly larger than that of fully indistinguishable photons
    (`S = E`) in the same interferometer and the same output set. (13) is not a bound in
    terms of any other quantity.
(c) "Three non-orthogonal sets of fully indistinguishable particles": every photon is in
    one of three pure internal states `|χ⟩, |η⟩, |µ⟩`, these are pairwise non-orthogonal,
    and (for the question to be about three sets, not fewer) pairwise distinct as rays.
    We take three unit vectors in `ℂ²` with pairwise overlap modulus exactly `1/2`; modulus
    `1/2 ≠ 0` gives non-orthogonality and `1/2 < 1` gives distinct rays (equality in
    Cauchy–Schwarz fails). Each set is non-empty: five photons in each state.

## The answer frozen here

`ThreeSetAnomalousBunching`: there are a `15 × 15` unitary `U`, a set `κ` of two output
modes, three unit internal states in `ℂ²` with pairwise overlap modulus `1/2`, and an
assignment of the 15 input photons to these states with five photons per state, such that
the probability (2) that all 15 photons leave in `κ` is a real number strictly larger than
the same probability when every photon carries the first state (fully indistinguishable
photons). Hence the paper's three-set question has a negative answer: (13) fails for a
three-set distinguishability matrix (`Ineq13FailsForThreeSets`).

Proof files: `BosonBunchingMain` (`BosonBunching.threeSetAnomalousBunching`).
-/

namespace BosonBunching

open Matrix
open scoped ComplexOrder

/-- Eq. (3) of arXiv:2601.13792: `H_{i,j} = ∑_{k ∈ κ} U*_{k,i} U_{k,j}`, photons in the first
`n` input modes of the `m`-mode interferometer `U`, detection subset `κ` of output modes. -/
def bunchingMatrix {m n : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (κ : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ k ∈ κ, star (U k (Fin.castLE hnm i)) * U k (Fin.castLE hnm j)

/-- Inner product `⟨ψ|χ⟩` on `ℂ^d`, conjugate-linear in the first argument. -/
def overlap {d : ℕ} (ψ χ : Fin d → ℂ) : ℂ := ∑ a, star (ψ a) * χ a

/-- A unit vector of `ℂ^d`. -/
def IsUnitVector {d : ℕ} (ψ : Fin d → ℂ) : Prop := ∑ a, Complex.normSq (ψ a) = 1

/-- Eq. (4): the distinguishability matrix `S_{i,j} = ⟨ϕᵢ|ϕⱼ⟩`. -/
def distinguishabilityMatrix {n d : ℕ} (ϕ : Fin n → Fin d → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => overlap (ϕ i) (ϕ j)

/-- Eq. (2): the multimode bunching probability `P_κ = perm (H ⊙ S)`. -/
noncomputable def bunchingProbability {m n d : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (κ : Finset (Fin m)) (ϕ : Fin n → Fin d → ℂ) : ℂ :=
  (bunchingMatrix hnm U κ ⊙ distinguishabilityMatrix ϕ).permanent

/-- **The frozen answer.** Three non-orthogonal sets of fully indistinguishable photons
(five photons in each of three unit states of `ℂ²` with pairwise overlap modulus `1/2`)
bunch into a two-mode output set of a 15-mode interferometer with strictly larger
probability (2) than 15 fully indistinguishable photons (all in the first state). -/
def ThreeSetAnomalousBunching : Prop :=
  ∃ (U : Matrix (Fin 15) (Fin 15) ℂ) (κ : Finset (Fin 15)) (χ : Fin 3 → Fin 2 → ℂ)
    (g : Fin 15 → Fin 3),
    U ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧ κ.card = 2 ∧
    (∀ s, IsUnitVector (χ s)) ∧
    (∀ s t, s ≠ t → ‖overlap (χ s) (χ t)‖ = 1 / 2) ∧
    (∀ s, (Finset.univ.filter fun i => g i = s).card = 5) ∧
    ∃ p q : ℝ,
      bunchingProbability le_rfl U κ (fun _ => χ 0) = p ∧
      bunchingProbability le_rfl U κ (fun i => χ (g i)) = q ∧
      p < q

/-- **Corollary form (the paper's inequality (13)).** For some three-set distinguishability
matrix `S` (pairwise overlap modulus `1/2`, five photons per state), (13) fails for some
positive semidefinite Hermitian `H` of the form (3). -/
def Ineq13FailsForThreeSets : Prop :=
  ∃ (χ : Fin 3 → Fin 2 → ℂ) (g : Fin 15 → Fin 3),
    (∀ s, IsUnitVector (χ s)) ∧
    (∀ s t, s ≠ t → ‖overlap (χ s) (χ t)‖ = 1 / 2) ∧
    (∀ s, (Finset.univ.filter fun i => g i = s).card = 5) ∧
    ∃ (U : Matrix (Fin 15) (Fin 15) ℂ) (κ : Finset (Fin 15)),
      U ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧
      (bunchingMatrix le_rfl U κ).PosSemidef ∧
      ¬ ((bunchingMatrix le_rfl U κ ⊙ distinguishabilityMatrix fun i => χ (g i)).permanent.re ≤
          (bunchingMatrix le_rfl U κ).permanent.re)

/-! ## Tests of the definitions -/

/-- Fully indistinguishable photons (the same unit internal state for all) have `S = E`, so
(2) reduces to `perm H` (the remark after (6)). -/
theorem distinguishabilityMatrix_const {n d : ℕ} (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ) :
    distinguishabilityMatrix (fun _ : Fin n => ψ) = Matrix.of fun _ _ => 1 := by
  ext i j
  simp only [distinguishabilityMatrix, overlap, Matrix.of_apply]
  have h : (∑ a, star (ψ a) * ψ a) = ((∑ a, Complex.normSq (ψ a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [h, hψ, Complex.ofReal_one]

theorem bunchingProbability_identical {m n d : ℕ} (hnm : n ≤ m)
    (U : Matrix (Fin m) (Fin m) ℂ) (κ : Finset (Fin m)) (ψ : Fin d → ℂ) (hψ : IsUnitVector ψ) :
    bunchingProbability hnm U κ (fun _ : Fin n => ψ) = (bunchingMatrix hnm U κ).permanent := by
  unfold bunchingProbability
  rw [distinguishabilityMatrix_const ψ hψ]
  congr 1
  ext i j
  simp

/-- The 50:50 beam splitter `(1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def beamSplitter : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹; (Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]

theorem permanent_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, hu, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, mul_comm]

lemma inv_sqrt_two_mul_self : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Hong–Ou–Mandel test of (2)–(4): two identical photons on a balanced beam splitter both
leave in output 0 with probability `1/2`. -/
theorem hom_identical :
    bunchingProbability le_rfl beamSplitter {0} (fun _ : Fin 2 => ![(1 : ℂ), 0]) = 1 / 2 := by
  simp only [bunchingProbability, permanent_fin_two, hadamard_apply, bunchingMatrix,
    distinguishabilityMatrix, overlap, Finset.sum_singleton, Fin.sum_univ_two, beamSplitter]
  simp [inv_sqrt_two_mul_self]
  norm_num

/-- Orthogonally polarised (distinguishable) photons: probability `1/4 = (1/2)·(1/2)`. -/
theorem hom_orthogonal :
    bunchingProbability le_rfl beamSplitter {0} ![![(1 : ℂ), 0], ![0, 1]] = 1 / 4 := by
  simp only [bunchingProbability, permanent_fin_two, hadamard_apply, bunchingMatrix,
    distinguishabilityMatrix, overlap, Finset.sum_singleton, Fin.sum_univ_two, beamSplitter]
  simp [inv_sqrt_two_mul_self]
  norm_num

/-- With `κ` = all outputs the probability is `1` (normalisation check). -/
theorem hom_all_outputs :
    bunchingProbability le_rfl beamSplitter Finset.univ (fun _ : Fin 2 => ![(1 : ℂ), 0]) = 1 := by
  simp only [bunchingProbability, permanent_fin_two, hadamard_apply, bunchingMatrix,
    distinguishabilityMatrix, overlap, Fin.sum_univ_two, beamSplitter]
  simp [inv_sqrt_two_mul_self]
  norm_num

end BosonBunching
