import BlockTower.BlockTowerOpt

/-!
# Consequences of the single-tower conditions

* the telescoped forces `u_i = N - t_i - 2(k-i) - [i ≤ j] V` (`forces_eq`), hence
  `t_j ≤ 2j` and `t_1 ≤ 2`;
* the global moment bound `2 ∑ x_i + V (x_{j+1} - 1) ≤ 0` (`moment_bound`);
* one step of the backward cut recursion (`cut_step`) and the cut inequality
  (`cut_start`).  No sign of any moment is assumed.
-/

namespace BlockTower

open Finset

lemma sum_Icc_one (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ Icc 1 n, f i = ∑ r ∈ range n, f (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

section
variable {N k : ℕ} {t : ℕ → ℝ} {j : ℕ} {y : ℕ → ℝ} {c p : ℝ} {u τ : ℕ → ℝ}

/-- Telescoped force recursion. -/
lemma forces_eq (h : SingleTowerConditions N k t j y c p u τ) (hjk : j < k)
    (htk : t k = N) :
    ∀ i, 1 ≤ i → i ≤ k →
      u i = N - t i - 2 * ((k : ℝ) - i) - (if i ≤ j then (N : ℝ) - 2 * k else 0) := by
  obtain ⟨_, _, _, _, _, huk, _, hu, _, _⟩ := h
  intro i hi1 hik
  induction hd : k - i generalizing i with
  | zero =>
    have : i = k := by omega
    subst this
    rw [huk, htk, if_neg (by omega)]
    ring
  | succ n ih =>
    have hlt : i < k := by omega
    rw [hu i hi1 hlt, ih (i + 1) (by omega) (by omega) (by omega)]
    unfold extLoad towerLoad
    simp only [Nat.add_sub_cancel]
    push_cast
    by_cases h1 : i + 1 ≤ j
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; ring
    · by_cases h2 : i = j
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]; ring
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]; ring

lemma tension (h : SingleTowerConditions N k t j y c p u τ) (hj1 : 1 ≤ j) (hjk : j < k)
    (htk : t k = N) : ∀ i, 1 ≤ i → i ≤ j → t i ≤ 2 * i := by
  intro i hi1 hij
  have hf := forces_eq h hjk htk i hi1 (by omega)
  rw [if_pos hij] at hf
  have := h.2.2.2.2.1 i hi1 (by omega)
  linarith

/-- Global moment bound (lower bounds for every centre). -/
lemma moment_bound (h : SingleTowerConditions N k t j y c p u τ) (hj1 : 1 ≤ j)
    (hjk : j < k) (hV : 2 * k < N) :
    2 * ∑ i ∈ Icc 1 k, spineX k t i + ((N : ℝ) - 2 * k) * (spineX k t (j + 1) - 1) ≤ 0 := by
  obtain ⟨hy, hc, hp, hm, -⟩ := h
  set x := spineX k t
  have hVpos : (0 : ℝ) < (N : ℝ) - 2 * k := by
    have : ((2 * k : ℕ) : ℝ) < N := by exact_mod_cast hV
    push_cast at this; linarith
  have hk1 : 1 ≤ k := by omega
  have hysum : ∑ i ∈ Icc 1 (k - 1), (x (i + 1) - 1 / 2) ≤ ∑ i ∈ Icc 1 (k - 1), (y i + 1 / 2) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have := hy i hi.1 (by omega)
    linarith
  have hpj : x (j + 1) - 1 ≤ p := le_trans (hy j hj1 hjk) hp
  have hVp : ((N : ℝ) - 2 * k) * (x (j + 1) - 1) ≤ ((N : ℝ) - 2 * k) * p :=
    mul_le_mul_of_nonneg_left hpj hVpos.le
  -- reindex
  have e1 : ∑ i ∈ Icc 1 k, (x i + 1 / 2) = ∑ i ∈ Icc 1 k, x i + k / 2 := by
    rw [Finset.sum_add_distrib]; simp; ring
  have e2 : ∑ i ∈ Icc 1 (k - 1), (x (i + 1) - 1 / 2) =
      ∑ i ∈ Icc 1 (k - 1), x (i + 1) - ((k : ℝ) - 1) / 2 := by
    rw [Finset.sum_sub_distrib]; simp
    rw [Nat.cast_sub hk1]; push_cast; ring
  have e3 : ∑ i ∈ Icc 1 (k - 1), x (i + 1) + x 1 = ∑ i ∈ Icc 1 k, x i := by
    rw [sum_Icc_one, sum_Icc_one]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ' (fun r => x (r + 1)), Nat.add_sub_cancel]
  linarith

/-- The monotone envelope `u ↦ u (M + 1/2) / (1 + u)` on `[uL, uU] ⊆ [0, ∞)`. -/
lemma env_le_max {M uL uU uu : ℝ} (h0 : 0 ≤ uL) (h1 : uL ≤ uu) (h2 : uu ≤ uU) :
    uu * (M + 1 / 2) / (1 + uu) ≤
      max (uL * (M + 1 / 2) / (1 + uL)) (uU * (M + 1 / 2) / (1 + uU)) := by
  have hp : 0 < 1 + uu := by linarith
  have hpL : 0 < 1 + uL := by linarith
  have hpU : 0 < 1 + uU := by linarith
  rcases le_total 0 (M + 1 / 2) with hM | hM
  · apply le_max_of_le_right
    rw [div_le_div_iff₀ hp hpU]
    nlinarith
  · apply le_max_of_le_left
    rw [div_le_div_iff₀ hp hpL]
    nlinarith

/-- One step of the backward cut recursion, as a pure inequality. -/
lemma cut_step_real {τi τn ω xn yi ui M : ℝ}
    (hτ : τi = τn + ω * xn - yi - 1 / 2) (hT : τn + ω * xn ≤ M)
    (hy : xn - 1 ≤ yi) (hu : 0 ≤ ui) (hτu : τi ≤ ui * (yi + 1)) :
    τi ≤ M - xn + 1 / 2 ∧ τi ≤ ui * (M + 1 / 2) / (1 + ui) := by
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have h1 : ui * τi ≤ ui * (M - yi - 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hu
  nlinarith

/-- The cut recursion step for the stack: below the tower (`i ≠ j`, `2 ≤ i < k`). -/
lemma cut_step (h : SingleTowerConditions N k t j y c p u τ) {i : ℕ} (hi2 : 2 ≤ i)
    (hik : i < k) (hij : i ≠ j) {M : ℝ}
    (hM : τ (i + 1) + extLoad t (i + 1) * spineX k t (i + 1) ≤ M) :
    τ i ≤ M - spineX k t (i + 1) + 1 / 2 ∧ τ i ≤ u i * (M + 1 / 2) / (1 + u i) := by
  obtain ⟨hy, -, -, -, hu0, -, -, -, hτ, hcon⟩ := h
  have e := hτ i hi2 hik
  simp only [towerLoad, if_neg hij, zero_mul, sub_zero] at e
  exact cut_step_real e hM (hy i (by omega) hik) (hu0 i (by omega) hik) (hcon i hi2 hik).2

/-- The cut inequality `τ_c ≥ u_c (x_c - 1)`. -/
lemma cut_start (h : SingleTowerConditions N k t j y c p u τ) {c0 : ℕ} (hc2 : 2 ≤ c0)
    (hck : c0 < k) : u c0 * (spineX k t c0 - 1) ≤ τ c0 := by
  obtain ⟨hy, -, -, -, hu0, -, -, -, -, hcon⟩ := h
  have h1 := (hcon c0 hc2 hck).1
  have h2 := hy (c0 - 1) (by omega) (by omega)
  rw [show c0 - 1 + 1 = c0 by omega] at h2
  have := mul_le_mul_of_nonneg_left h2 (hu0 c0 (by omega) hck)
  linarith

end

end BlockTower
