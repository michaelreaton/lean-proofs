import BosonBunching

/-!
# Three non-orthogonal sets of photons can bunch anomalously: proofs

Each theorem of `Challenge` is proved here from the library `BosonBunching`, which makes the same
definitions and develops the proofs.
-/

namespace BosonBunching.Statement

open Matrix in
open scoped ComplexOrder in
/-- **Three sets.**  Fifteen photons, five in each of three unit states of `ℂ²` with
pairwise overlap modulus `1/2`, leave a 15-mode interferometer through a set of two
output modes with strictly larger probability than fifteen identical photons. -/
theorem threeSetAnomalousBunching : ThreeSetAnomalousBunching :=
  _root_.BosonBunching.threeSetAnomalousBunching

open Matrix in
open scoped ComplexOrder in
/-- Inequality (13) of the paper fails for a three-set distinguishability matrix. -/
theorem ineq13FailsForThreeSets : Ineq13FailsForThreeSets :=
  _root_.BosonBunching.ineq13FailsForThreeSets

open Matrix in
open scoped ComplexOrder in
open Matrix in
open scoped ComplexOrder in
/-- **Positive overlaps.**  Nineteen photons in three unit states of `ℂ²` with real positive
overlaps `4/5`, `4/5` and `7/25`, each state used, in the first nineteen inputs of a
20-mode interferometer, leave through a set of two output modes with strictly larger
probability than nineteen identical photons. -/
theorem positiveOverlapAnomalousBunching : PositiveOverlapAnomalousBunching :=
  _root_.BosonBunching.positiveOverlapAnomalousBunching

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
        p < q :=
  _root_.BosonBunching.mathlibOnly_threeSetAnomalousBunching

end BosonBunching.Statement
