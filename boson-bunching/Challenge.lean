import Mathlib

/-!
# Three non-orthogonal sets of photons can bunch anomalously: statements

L. J. Pioge, L. Novo and N. J. Cerf, *Limits of multimode bunching for boson sampling
validation: anomalous bunching induced by time delays*, arXiv:2601.13792v1, §III.B.5 and §V,
ask whether three non-orthogonal sets of fully indistinguishable photons can violate their
inequality (13), `perm (H ⊙ S) ≤ perm H`.  One photon enters each of the first `n` inputs of an
`m`-mode unitary interferometer `U`; `bunchingMatrix` is `H` of their (3), `H i j =
∑ k ∈ κ, star (U k i) * U k j` for a set `κ` of output modes; `overlap` is the inner product,
conjugate-linear in its first argument, and `distinguishabilityMatrix` is `S` of their (4); and
`bunchingProbability` is their (2), the permanent of the entrywise product `H ⊙ S`, the
probability that all photons leave through `κ`.  Identical photons all carry the first state.

This file contains the definitions and the statements; the proofs are in `Solution`.
-/

noncomputable section

namespace BosonBunching

open Matrix in
open scoped ComplexOrder in
/-- Eq. (3) of arXiv:2601.13792: `H_{i,j} = ∑_{k ∈ κ} U*_{k,i} U_{k,j}`, photons in the first
`n` input modes of the `m`-mode interferometer `U`, detection subset `κ` of output modes. -/
def bunchingMatrix {m n : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (κ : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ k ∈ κ, star (U k (Fin.castLE hnm i)) * U k (Fin.castLE hnm j)

open Matrix in
open scoped ComplexOrder in
/-- Inner product `⟨ψ|χ⟩` on `ℂ^d`, conjugate-linear in the first argument. -/
def overlap {d : ℕ} (ψ χ : Fin d → ℂ) : ℂ := ∑ a, star (ψ a) * χ a

open Matrix in
open scoped ComplexOrder in
/-- A unit vector of `ℂ^d`. -/
def IsUnitVector {d : ℕ} (ψ : Fin d → ℂ) : Prop := ∑ a, Complex.normSq (ψ a) = 1

open Matrix in
open scoped ComplexOrder in
/-- Eq. (4): the distinguishability matrix `S_{i,j} = ⟨ϕᵢ|ϕⱼ⟩`. -/
def distinguishabilityMatrix {n d : ℕ} (ϕ : Fin n → Fin d → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => overlap (ϕ i) (ϕ j)

open Matrix in
open scoped ComplexOrder in
/-- Eq. (2): the multimode bunching probability `P_κ = perm (H ⊙ S)`. -/
noncomputable def bunchingProbability {m n d : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (κ : Finset (Fin m)) (ϕ : Fin n → Fin d → ℂ) : ℂ :=
  (bunchingMatrix hnm U κ ⊙ distinguishabilityMatrix ϕ).permanent

open Matrix in
open scoped ComplexOrder in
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

open Matrix in
open scoped ComplexOrder in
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

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped ComplexOrder in
/-- **Statement (stricter reading).** Three sets with all pairwise overlaps real and positive
(`4/5, 4/5, 7/25`) bunch anomalously: 19 photons, each of the three states used, in a 20-mode
interferometer with one vacuum input, two observed output modes. -/
def PositiveOverlapAnomalousBunching : Prop :=
  ∃ (U : Matrix (Fin 20) (Fin 20) ℂ) (κ : Finset (Fin 20)) (χ : Fin 3 → Fin 2 → ℂ)
    (g : Fin 19 → Fin 3),
    U ∈ Matrix.unitaryGroup (Fin 20) ℂ ∧ κ.card = 2 ∧
    (∀ s, IsUnitVector (χ s)) ∧
    overlap (χ 0) (χ 1) = 4 / 5 ∧ overlap (χ 1) (χ 2) = 4 / 5 ∧ overlap (χ 0) (χ 2) = 7 / 25 ∧
    (∀ s, 0 < (Finset.univ.filter fun i => g i = s).card) ∧
    ∃ p q : ℝ,
      bunchingProbability (by norm_num : 19 ≤ 20) U κ (fun _ => χ 0) = p ∧
      bunchingProbability (by norm_num : 19 ≤ 20) U κ (fun i => χ (g i)) = q ∧
      p < q

end BosonBunching

namespace BosonBunching.Statement

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped ComplexOrder in
/-- **Three sets.**  Fifteen photons, five in each of three unit states of `ℂ²` with
pairwise overlap modulus `1/2`, leave a 15-mode interferometer through a set of two
output modes with strictly larger probability than fifteen identical photons. -/
theorem threeSetAnomalousBunching : ThreeSetAnomalousBunching := by
  sorry

open Matrix in
open scoped ComplexOrder in
/-- Inequality (13) of the paper fails for a three-set distinguishability matrix. -/
theorem ineq13FailsForThreeSets : Ineq13FailsForThreeSets := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open Matrix in
open scoped ComplexOrder in
open Matrix in
open scoped ComplexOrder in
/-- **Positive overlaps.**  Nineteen photons in three unit states of `ℂ²` with real positive
overlaps `4/5`, `4/5` and `7/25`, each state used, in the first nineteen inputs of a
20-mode interferometer, leave through a set of two output modes with strictly larger
probability than nineteen identical photons. -/
theorem positiveOverlapAnomalousBunching : PositiveOverlapAnomalousBunching := by
  sorry

-- The next declarations come from another library file; start Lean's cache of abstracted
-- proofs afresh, as it is in that file, so they elaborate to the same constants.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- `threeSetAnomalousBunching` with every definition of the library written out in
Mathlib's terms. -/
theorem mathlibOnly_threeSetAnomalousBunching :
    ∃ (U : Matrix (Fin 15) (Fin 15) ℂ) (κ : Finset (Fin 15)) (χ : Fin 3 → Fin 2 → ℂ)
      (g : Fin 15 → Fin 3),
      U ∈ Matrix.unitaryGroup (Fin 15) ℂ ∧ κ.card = 2 ∧
      (∀ s, ∑ a, Complex.normSq (χ s a) = 1) ∧
      (∀ s t, s ≠ t → ‖∑ a, star (χ s a) * χ t a‖ = 1 / 2) ∧
      (∀ s, (Finset.univ.filter fun i => g i = s).card = 5) ∧
      ∃ p q : ℝ,
        (Matrix.of fun i j : Fin 15 =>
            (∑ k ∈ κ, star (U k i) * U k j) * ∑ a, star (χ 0 a) * χ 0 a).permanent = p ∧
        (Matrix.of fun i j : Fin 15 =>
            (∑ k ∈ κ, star (U k i) * U k j) * ∑ a, star (χ (g i) a) * χ (g j) a).permanent = q ∧
        p < q := by
  sorry

end BosonBunching.Statement
