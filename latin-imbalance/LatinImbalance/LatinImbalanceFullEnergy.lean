import LatinImbalance.LatinImbalanceFullStatement

/-! # Comparing the discrete objective and the independent-draw energy -/

namespace LatinImbalanceFull
open LatinImbalance Finset
open scoped BigOperators

variable {k n : ℕ} [NeZero n]

lemma self_deviation (x : Fin k → ℝ) : deviation x x = (k : ℝ) / 3 := by
  simp [deviation, abs_of_nonneg (show 0 ≤ (k : ℝ) / 3 by positivity)]

omit [NeZero n] in
lemma energy_nonneg (p : Fin k → Equiv.Perm (Fin n)) : 0 ≤ energy p :=
  div_nonneg (expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _) (by norm_num)

omit [NeZero n] in
lemma diagonal (x : Fin n) (a : ℝ) : (𝔼 y, if x = y then a else 0) = a / n := by
  rw [Fintype.expect_eq_sum_div_card]; simp

private noncomputable def cost (L : LatinRect k n) (x y : Fin n) : ℝ :=
  if x ≠ y then |(L.dist x y : ℝ) - (target k n : ℝ)| / n else 0

omit [NeZero n] in
private lemma cost_avg (L : LatinRect k n) :
    (𝔼 x, 𝔼 y, cost L x y) = 2 * (L.imbalance : ℝ) / (n : ℝ)^3 := by
  have he := congrArg (fun q : ℚ => (q : ℝ)) L.two_mul_imbalance
  dsimp at he
  have cast (P : Prop) [Decidable P] (q : ℚ) : ((if P then q else 0 : ℚ) : ℝ) = if P then (q : ℝ) else 0 := by split <;> simp
  push_cast at he
  simp only [cast] at he
  push_cast at he
  have it (a : ℝ) (P : Prop) [Decidable P] : (if P then a / n else 0) = (if P then a else 0) / n := by split <;> simp
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, cost, it,
    ← sum_div, ← he]
  ring

omit [NeZero n] in
private lemma scaled_dist (L : LatinRect k n) (x y : Fin n) :
    (∑ i, |points L.col x i - points L.col y i|) = (L.dist x y : ℝ) / n := by
  unfold LatinRect.dist points
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma compare_pair (L : LatinRect k n) (x y : Fin n) :
    |deviation (points L.col x) (points L.col y) - cost L x y -
      (if x = y then (k : ℝ) / 3 else 0)| ≤ (k : ℝ) / 3 / n := by
  by_cases e : x = y
  · subst y
    simp only [self_deviation, cost, ne_eq, not_true_eq_false, ite_false, ite_true, sub_zero,
      sub_self, abs_zero]
    positivity
  simp only [deviation, scaled_dist, cost, ite_eq_right e, ite_eq_left e, sub_zero]
  have h : (target k n : ℝ) / n - k / 3 = (k : ℝ) / 3 / n := by
    unfold target
    push_cast
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    field_simp
    ring
  have h₁ := abs_abs_sub_abs_le_abs_sub ((L.dist x y : ℝ) / n - k / 3)
    (((L.dist x y : ℝ) - (target k n : ℝ)) / n)
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h₁
  refine h₁.trans ?_
  rw [sub_div, sub_sub_sub_cancel_left, h, abs_of_nonneg (by positivity)]

lemma energy_bounds (L : LatinRect k n) :
    (L.imbalance : ℝ) / (n : ℝ)^3 ≤ energy L.col ∧
    energy L.col ≤ (L.imbalance : ℝ) / (n : ℝ)^3 + k / (3 * (n : ℝ)) := by
  have h := expect_le (s := univ) univ_nonempty fun x _ =>
    expect_le (s := univ) univ_nonempty fun y _ => compare_pair L x y
  have hc := (abs_expect_le _ _).trans
    ((expect_le_expect fun x _ => abs_expect_le univ
      (fun y => deviation (points L.col x) (points L.col y) - cost L x y -
        (if x = y then (k : ℝ) / 3 else 0))).trans h)
  simp only [expect_sub_distrib, diagonal, expect_const univ_nonempty, cost_avg] at hc
  unfold energy
  rw [abs_le] at hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨ha,hb⟩ := hc
  constructor <;> field_simp at ha hb ⊢ <;> linarith

lemma deviation_le (x y u v : Fin k → ℝ) :
    deviation x y ≤ deviation u v + (∑ i, |x i - u i|) + ∑ i, |y i - v i| := by
  have h : |(∑ i, |x i - y i|) - (∑ i, |u i - v i|)| ≤
      (∑ i, |x i - u i|) + ∑ i, |y i - v i| := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  unfold deviation
  linarith [abs_sub_le (∑ i, |x i - y i|) (∑ i, |u i - v i|) ((k : ℝ) / 3)]

end LatinImbalanceFull
