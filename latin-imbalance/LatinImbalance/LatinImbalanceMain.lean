import LatinImbalance.LatinImbalanceLower
import LatinImbalance.LatinImbalanceUpper

/-!
# Latin rectangles: cubic imbalance bounds uniform in the number of rows

Proof of `MainStatement` (see `LatinImbalanceStatement`): for every `k ≥ 1`,
`B k n ≥ (n³ − n)/12 − k n (n + 1)/6` for `n ≥ k`, `B k n ≤ 6 n³` for `n ≥ k (k⁵ + k)`, and
consequently `1/12 ≤ liminf B k n / n³` and `limsup B k n / n³ ≤ 6`.
-/

namespace LatinImbalance

open Filter

theorem upperBoundStatement : UpperBoundStatement := fun k n hk hn => upper_bound k n hk hn

lemma B_lower {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) ^ 3 - n) / 12 - (k : ℝ) * n * (n + 1) / 6 ≤ B k n := by
  refine le_B hn fun L => ?_
  have h := lower_bound hk L
  have h' : ((((n : ℚ) ^ 3 - n) / 12 - (k : ℚ) * n * (n + 1) / 6 : ℚ) : ℝ) ≤ (L.imbalance : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

lemma B_upper {k n : ℕ} (hk : 1 ≤ k) (hn : k * (k ^ 5 + k) ≤ n) : B k n ≤ 6 * (n : ℝ) ^ 3 := by
  obtain ⟨L, hL⟩ := upper_bound k n hk hn
  refine le_trans (B_le L) ?_
  have h' : (L.imbalance : ℝ) ≤ ((6 * (n : ℚ) ^ 3 : ℚ) : ℝ) := by exact_mod_cast hL
  push_cast at h'
  exact h'

theorem main : MainStatement := by
  intro k hk
  have hlow : ∀ n : ℕ, k ≤ n → ((n : ℝ) ^ 3 - n) / 12 - (k : ℝ) * n * (n + 1) / 6 ≤ B k n :=
    fun n hn => B_lower hk hn
  have hup : ∀ n : ℕ, k * (k ^ 5 + k) ≤ n → B k n ≤ 6 * (n : ℝ) ^ 3 := fun n hn => B_upper hk hn
  -- eventual bounds on `B k n / n³`
  have ev_up : ∀ᶠ n : ℕ in atTop, B k n / (n : ℝ) ^ 3 ≤ 6 := by
    filter_upwards [eventually_ge_atTop (k * (k ^ 5 + k) + 1)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      positivity
    rw [div_le_iff₀ hn0]
    exact hup n (by omega)
  have ev_low : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 / 12 - ε ≤ B k n / (n : ℝ) ^ 3 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge ((1 / 12 + (k : ℝ) / 3) / ε)
    filter_upwards [eventually_ge_atTop (max (max k N) 1)] with n hn
    have hkn : k ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    rw [le_div_iff₀ hn0]
    refine le_trans ?_ (hlow n hkn)
    have hεn : 1 / 12 + (k : ℝ) / 3 ≤ ε * n := by
      rw [div_le_iff₀ hε] at hN; nlinarith [mul_le_mul_of_nonneg_right hNn hε.le]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h1 : (n : ℝ) / 12 + (k : ℝ) * n * (n + 1) / 6 ≤ (1 / 12 + (k : ℝ) / 3) * (n : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hn1 hk0]
    have h2 : (1 / 12 + (k : ℝ) / 3) * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hεn this]
    nlinarith
  have cob_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => B k n / (n : ℝ) ^ 3) :=
    (isBoundedUnder_of_eventually_le ev_up).isCoboundedUnder_ge
  have cob_le : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => B k n / (n : ℝ) ^ 3) :=
    (isBoundedUnder_of_eventually_ge (ev_low 1 one_pos)).isCoboundedUnder_le
  refine ⟨hlow, hup, ?_, limsup_le_of_le cob_le ev_up⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := le_liminf_of_le cob_ge (ev_low ε hε)
  linarith

end LatinImbalance
