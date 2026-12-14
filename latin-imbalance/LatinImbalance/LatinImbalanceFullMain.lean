import LatinImbalance.LatinImbalanceFullTransfer

/-! # The limit, its finite error bars and a quadratic width bound -/

namespace LatinImbalanceFull
open LatinImbalance Filter
open scoped Topology

variable {k n : ℕ}

/-- Each finite template supplies a computable upper certificate for the limit. -/
lemma template_bound {m : ℕ} (hm : 1 ≤ m) (p : Fin k → Equiv.Perm (Fin m)) :
    coefficient k ≤ energy p + k / (2 * (m : ℝ)) := by
  refine csInf_le ?_ ⟨m, hm, p, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨r, _, q, rfl⟩
  exact add_nonneg (energy_nonneg q) (by positivity)

lemma finite_lower (hk : 1 ≤ k) (hn : k ≤ n) :
    coefficient k - 5 * k / (6 * (n : ℝ)) ≤ B k n / (n : ℝ)^3 := by
  have hn' : 1 ≤ n := hk.trans hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn')
  let : NeZero n := ⟨by omega⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)^3)]
  apply le_B hn
  intro L
  have h := template_bound hn' L.col
  have e := (energy_bounds L).2
  field_simp at h e ⊢
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (n : ℝ))]

lemma finite_upper (hk : 1 ≤ k) (hn : k ≤ n) :
    B k n / (n : ℝ)^3 ≤ coefficient k + k / (2 * Real.sqrt n) + 2 * (k : ℝ)^2 / n := by
  let : NeZero n := ⟨by omega⟩
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply le_csInf
  · exact ⟨_, 1, le_rfl, (fun _ => Equiv.refl _), rfl⟩
  rintro _ ⟨m, hm, p, rfl⟩
  let : NeZero m := ⟨by omega⟩
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact transfer hn p

theorem convergence (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => B k n / (n : ℝ)^3) atTop (𝓝 (coefficient k)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := h.const_div_atTop (5 * (k : ℝ) / 6)
  have b := (Real.tendsto_sqrt_atTop.comp h).const_div_atTop ((k : ℝ) / 2)
  have c := h.const_div_atTop (2 * (k : ℝ)^2)
  have lo := (tendsto_const_nhds (x := coefficient k)).sub a
  have hi := ((tendsto_const_nhds (x := coefficient k)).add b).add c
  rw [sub_zero] at lo
  rw [add_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [div_div] using finite_lower hk hn
  · filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [Function.comp_apply, div_div] using finite_upper hk hn

/-- Valiyaparampil's lower constant and the uniform upper construction now
bound the same ordinary limit. -/
theorem coefficient_bounds (hk : 1 ≤ k) : 1 / 12 ≤ coefficient k ∧ coefficient k ≤ 6 := by
  have h := convergence hk
  obtain ⟨_, _, hlo, hhi⟩ := LatinImbalance.main k hk
  rw [h.liminf_eq] at hlo
  rw [h.limsup_eq] at hhi
  exact ⟨hlo, hhi⟩

lemma quadratic_width (hk : 1 ≤ k) (hn : k^2 ≤ n) :
    B k n ≤ (17 / 2 : ℝ) * (n : ℝ)^3 := by
  have hkn : k ≤ n := by nlinarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.mpr hn₀
  have hsq : (k : ℝ)^2 ≤ n := by exact_mod_cast hn
  have hs' : (k : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt hn₀.le]
  have a : (k : ℝ) / (2 * Real.sqrt n) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have b : 2 * (k : ℝ)^2 / n ≤ 2 := by
    rw [div_le_iff₀ hn₀]; linarith
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)^3)]
  linarith [finite_upper hk hkn, (coefficient_bounds hk).2]

theorem main : LimitStatement := by
  intro k hk
  exact ⟨(coefficient_bounds hk).1, (coefficient_bounds hk).2, convergence hk,
    fun _ hn => ⟨finite_lower hk hn, finite_upper hk hn⟩, fun _ hn => quadratic_width hk hn⟩

end LatinImbalanceFull
