import Mathlib
import BosonBunching.BosonBunchingMain

/-!
# The main theorem restated from Mathlib definitions only

`mathlibOnly_threeSetAnomalousBunching` is `ThreeSetAnomalousBunching` with every project
definition unfolded into Mathlib vocabulary: (3) is `∑ k ∈ κ, star (U k i) * U k j` (photons
in all 15 input modes), (4) is `∑ a, star (χ (g i) a) * χ (g j) a`, (2) is
`Matrix.permanent` of the entrywise product, fully indistinguishable photons all carry `χ 0`.
It is proved from `BosonBunching.threeSetAnomalousBunching`.
-/

theorem BosonBunching.mathlibOnly_threeSetAnomalousBunching :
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
  obtain ⟨U, κ, χ, g, hU, hκ, hχ, hov, hg, p, q, h1, h2, hpq⟩ :=
    BosonBunching.threeSetAnomalousBunching
  exact ⟨U, κ, χ, g, hU, hκ, hχ, hov, hg, p, q, h1, h2, hpq⟩
