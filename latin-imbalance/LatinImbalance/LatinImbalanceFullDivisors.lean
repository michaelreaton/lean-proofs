import LatinImbalance.LatinImbalanceFullStatement

/-! # A sharper divisor average by charging the zero residue just once -/

namespace LatinImbalanceFull
open LatinImbalance Finset

private lemma corrected (m : ℕ) (hm : 0 < m) :
    (Gsum m : ℚ) ≤ (m : ℚ)^2 + ∑ d ∈ m.divisors, ((m / d : ℕ) * (d : ℚ)^2 - (d : ℚ)^2) := by
  let f (t d : ℕ) : ℚ := if d ∣ t then (d : ℚ)^2 else 0
  have e (t : ℕ) :
      ((Nat.gcd t m : ℕ) : ℚ)^2 + (if t = 0 then ∑ d ∈ m.divisors, (d : ℚ)^2 else 0) ≤
        (if t = 0 then (m : ℚ)^2 else 0) + ∑ d ∈ m.divisors, f t d := by
    by_cases ht : t = 0
    · simp [ht, f]
    have hg : t.gcd m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩
    have h := single_le_sum (f := f t) (fun d _ => by unfold f; positivity) hg
    simpa [f, ht, Nat.gcd_dvd_left] using h
  have h := sum_le_sum (s := range m) fun t _ => e t
  have h0 : 0 ∈ range m := mem_range.mpr hm
  have ed (d : ℕ) (hd : d ∈ m.divisors) :
      ∑ t ∈ range m, f t d = (m / d : ℕ) * (d : ℚ)^2 := by
    have hdm := (Nat.mem_divisors.mp hd).1
    unfold f
    rw [← sum_filter, sum_const, card_filter_dvd_range m d hdm (Nat.pos_of_dvd_of_pos hdm hm),
      nsmul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := f), sum_congr rfl ed] at h
  simp only [sum_ite_eq', h0, ite_true] at h
  unfold Gsum
  push_cast
  rw [sum_sub_distrib]
  linarith

private def charge (d : ℕ) : ℚ := ((d : ℚ) - 1) / (d : ℚ)^2

private lemma phi_charge (m : ℕ) (hm : 0 < m) :
    Phi m ≤ 1 + ∑ d ∈ m.divisors, charge d := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  unfold Phi
  rw [div_le_iff₀ (by positivity), add_mul, one_mul, ← Nat.sum_div_divisors m charge,
    sum_mul]
  refine (corrected m hm).trans (le_of_eq (congrArg _ (sum_congr rfl ?_)))
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd₀ : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hd' hm
  unfold charge
  rw [Nat.cast_div hd' hd₀.ne']
  field_simp

private lemma telescope (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ Ioc 0 K, charge d / d ≤ 1 / 2 - 1 / ((K : ℚ) + 1) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [charge]
  | succ K hK ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have step (d : ℕ) (hd : 0 < d) :
        charge d / d ≤ 1 / (d : ℚ) - 1 / ((d : ℚ) + 1) := by
      have hd' : (0 : ℚ) < d := by exact_mod_cast hd
      unfold charge
      field_simp
      nlinarith
    have h := step (K + 1) (by omega)
    push_cast at h ⊢
    linarith

/-- The zero residue contributes exactly one to Φ. The remaining average is at most 1/2. -/
lemma mean_phi (K : ℕ) (hK : 1 ≤ K) : ∑ m ∈ Ioc 0 K, Phi m ≤ 3 / 2 * K := by
  have e (m : ℕ) (hm : m ∈ Ioc 0 K) :
      Phi m ≤ 1 + ∑ d ∈ Ioc 0 K, if d ∣ m then charge d else 0 := by
    have he := phi_charge m (mem_Ioc.mp hm).1
    rwa [divisors_eq_filter K m hm, sum_filter] at he
  have h := sum_le_sum e
  rw [sum_add_distrib, sum_comm, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at h
  have est (d : ℕ) (hd : d ∈ Ioc 0 K) :
      (∑ m ∈ Ioc 0 K, if d ∣ m then charge d else 0) ≤ K * (charge d / d) := by
    rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hn : 0 ≤ charge d := div_nonneg (by linarith) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℚ)) hn).trans_eq ?_
    ring
  have hg := sum_le_sum est
  rw [← mul_sum] at hg
  have ht : ∑ d ∈ Ioc 0 K, charge d / d ≤ 1 / 2 :=
    (telescope K hK).trans (sub_le_self _ (by positivity))
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) K)]

theorem split_three (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 0 < a ∧ a < k ∧ Phi a + Phi (k - a) ≤ 3 := by
  have hne : (Ioc 0 (k - 1)).Nonempty := ⟨1, by simp; omega⟩
  have he : ∑ a ∈ Ioc 0 (k - 1), Phi (k - a) = ∑ a ∈ Ioc 0 (k - 1), Phi a := by
    apply sum_nbij' (fun a => k - a) (fun a => k - a)
    · intro a ha; simp only [mem_Ioc] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioc] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioc] at ha; omega
    · intro a ha; simp only [mem_Ioc] at ha; omega
    · intro a _; rfl
  have hs : ∑ a ∈ Ioc 0 (k - 1), (Phi a + Phi (k - a)) ≤ ∑ _a ∈ Ioc 0 (k - 1), (3 : ℚ) := by
    rw [sum_add_distrib, he, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    linarith [mean_phi (k-1) (by omega)]
  obtain ⟨a, ha, h⟩ := exists_le_of_sum_le hne hs
  rw [mem_Ioc] at ha
  exact ⟨a, ha.1, by omega, h⟩

end LatinImbalanceFull
