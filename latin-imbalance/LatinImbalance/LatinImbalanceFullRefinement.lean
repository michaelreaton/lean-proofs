import LatinImbalance.LatinImbalanceFullRefinementStatement
import LatinImbalance.LatinImbalanceFullDivisors
import LatinImbalance.LatinImbalanceFullStack
import LatinImbalance.LatinImbalanceFullFold

/-! # Uniform upper bound 2 for the limiting coefficient -/

namespace LatinImbalanceFull
open LatinImbalance

theorem uniform (k : ℕ) (hk : 1 ≤ k) : coefficient k ≤ 2 := by
  by_cases h : k = 1
  · subst k
    refine (single_block 1 le_rfl).trans ?_
    norm_num [Phi, Gsum]
  obtain ⟨a, ha, hak, hp⟩ := split_three k (by omega)
  have hq : (Phi a : ℝ) + Phi (k - a) ≤ 3 := by exact_mod_cast hp
  have hs := subadditive a (k - a) ha (by omega)
  rw [Nat.add_sub_of_le hak.le] at hs
  linarith [single_block a ha, single_block (k-a) (by omega)]

theorem nine_halves (k n : ℕ) (hk : 1 ≤ k) (hn : k^2 ≤ n) :
    B k n ≤ (9 / 2 : ℝ) * (n : ℝ)^3 := by
  have hkn : k ≤ n := by nlinarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.mpr hn₀
  have hsq : (k : ℝ)^2 ≤ n := by exact_mod_cast hn
  have hs' : (k : ℝ) ≤ Real.sqrt n := by nlinarith [Real.sq_sqrt hn₀.le]
  have a : (k : ℝ) / (2 * Real.sqrt n) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have b : 2 * (k : ℝ)^2 / n ≤ 2 := by
    rw [div_le_iff₀ hn₀]; linarith
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)^3)]
  linarith [finite_upper hk hkn, uniform k hk]

theorem six (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k^2 ≤ 3*n) :
    B k n ≤ 6 * (n : ℝ)^3 := by
  have hkn : k ≤ n := by
    by_cases h : k = 1
    · subst k; omega
    have : 2 ≤ k := by omega
    nlinarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.mpr hn₀
  have hsq : 2 * (k : ℝ)^2 ≤ 3*n := by exact_mod_cast hn
  have hs' : (k : ℝ) ≤ 2 * Real.sqrt n := by nlinarith [Real.sq_sqrt hn₀.le]
  have a : (k : ℝ) / (2 * Real.sqrt n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have b : 2 * (k : ℝ)^2 / n ≤ 3 := by
    rw [div_le_iff₀ hn₀]; linarith
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)^3)]
  linarith [finite_upper hk hkn, uniform k hk]

theorem refinement : RefinementStatement :=
  ⟨subadditive, single_block, uniform, nine_halves, six⟩

end LatinImbalanceFull
