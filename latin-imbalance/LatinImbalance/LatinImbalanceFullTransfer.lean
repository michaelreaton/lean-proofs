import LatinImbalance.LatinImbalanceFullEnergy
import LatinImbalance.LatinImbalanceFullRepair
import LatinImbalance.LatinImbalanceFullSample

/-! # From any finite template to a Latin rectangle of prescribed width -/

namespace LatinImbalanceFull
open LatinImbalance Finset
open scoped BigOperators

variable {k m n : ℕ} [NeZero m] [NeZero n]

private noncomputable def loss (k m n : ℕ) : ℝ :=
  (Real.sqrt n / 2 + (2 * (k : ℝ) - 1/2) + n * (1 / (2 * (m : ℝ)))) / n

private lemma coordinates (hkn : k ≤ n) (p : Fin k → Equiv.Perm (Fin m)) :
    ∃ L : (Fin n → Fin m) → LatinRect k n, ∀ (x : Fin n) (i : Fin k),
      (𝔼 s, |points (L s).col x i - points p (s x) i|) ≤ loss k m n := by
  classical
  choose L hL using fun s : Fin n → Fin m => repair k n hkn (fun i => ranking (p i ∘ s))
  refine ⟨L, fun x i => ?_⟩
  let r (s : Fin n → Fin m) := ((ranking (p i ∘ s) x).val : ℝ)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine le_trans (b := 𝔼 s : Fin n → Fin m,
    (|r s - n * points p (s x) i| + (2 * ((k : ℝ) - 1) + 1/2)) / n) ?_ ?_
  · apply expect_le_expect
    intro s _
    have he : points (L s).col x i - points p (s x) i =
        (((L s).col i x).val + (1/2 : ℝ) - n * points p (s x) i) / n := by
      rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
      rfl
    rw [he, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    have h : |(((L s).col i x).val : ℝ) - r s| ≤ 2 * ((k : ℝ) - 1) := hL s i x
    have ha := abs_le.mp h
    have hb := abs_le.mp (le_refl |r s - n * points p (s x) i|)
    rw [abs_le]
    constructor <;> linarith
  · rw [← expect_div, expect_add_distrib, expect_const univ_nonempty]
    unfold loss
    apply div_le_div_of_nonneg_right _ hn.le
    unfold r points
    linarith [rank_bound (p i) x]

omit [NeZero n] in
private lemma original_pair (p : Fin k → Equiv.Perm (Fin m)) (x y : Fin n) :
    (𝔼 s : Fin n → Fin m, deviation (points p (s x)) (points p (s y))) ≤
      2 * energy p + (if x = y then (k : ℝ) / 3 else 0) := by
  by_cases e : x = y
  · subst y
    simp only [self_deviation, expect_const univ_nonempty, ite_true]
    linarith [energy_nonneg p]
  rw [ite_eq_right e, twoDraw x y e (fun a b => deviation (points p a) (points p b))]
  unfold energy
  linarith

omit [NeZero n] in
private lemma repaired_pair (p : Fin k → Equiv.Perm (Fin m))
    (L : (Fin n → Fin m) → LatinRect k n)
    (hL : ∀ (x : Fin n) (i : Fin k),
      (𝔼 s, |points (L s).col x i - points p (s x) i|) ≤ loss k m n) (x y : Fin n) :
    (𝔼 s, deviation (points (L s).col x) (points (L s).col y)) ≤
      2 * energy p + (if x = y then (k : ℝ) / 3 else 0) + 2 * k * loss k m n := by
  have h (z : Fin n) : (∑ i, 𝔼 s, |points (L s).col z i - points p (s z) i|) ≤
      k * loss k m n := by
    simpa using sum_le_sum (s := univ) fun i _ => hL z i
  refine (expect_le_expect (s := univ) fun s _ => deviation_le
    (points (L s).col x) (points (L s).col y) (points p (s x)) (points p (s y))).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_sum_comm, expect_sum_comm]
  linarith [h x, h y, original_pair p x y]

private lemma averaged (hkn : k ≤ n) (p : Fin k → Equiv.Perm (Fin m)) :
    2 * (B k n / (n : ℝ)^3) ≤
      2 * energy p + (k : ℝ) / 3 / n + 2 * k * loss k m n := by
  obtain ⟨L, hL⟩ := coordinates hkn p
  let f (x y : Fin n) (s : Fin n → Fin m) :=
    deviation (points (L s).col x) (points (L s).col y)
  have h (s : Fin n → Fin m) : 2 * (B k n / (n : ℝ)^3) ≤ 𝔼 x, 𝔼 y, f x y s := by
    have hb := (div_le_div_of_nonneg_right (B_le (L s))
      (show 0 ≤ (n : ℝ)^3 by positivity)).trans (energy_bounds (L s)).1
    unfold energy at hb
    unfold f
    linarith
  refine (le_expect univ_nonempty (fun s _ => h s)).trans ?_
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro x _
  rw [expect_comm]
  refine (expect_le_expect fun y _ => repaired_pair p L hL x y).trans ?_
  rw [expect_add_distrib, expect_add_distrib, diagonal, expect_const univ_nonempty,
    expect_const univ_nonempty]

/-- The sampling comparison does not require k ≤ m or any column condition on p. -/
theorem transfer (hkn : k ≤ n) (p : Fin k → Equiv.Perm (Fin m)) :
    B k n / (n : ℝ)^3 ≤ energy p + (k : ℝ) / (2 * m) +
      k / (2 * Real.sqrt n) + 2 * (k : ℝ)^2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs := Real.sqrt_pos.mpr hn
  have he : (k : ℝ) / (2 * Real.sqrt n) = k * Real.sqrt n / (2 * n) := by
    field_simp
    rw [Real.sq_sqrt hn.le]
  have h := averaged hkn p
  unfold loss at h
  rw [he]
  field_simp at h ⊢
  nlinarith [show 0 ≤ (k : ℝ) * m by positivity]

end LatinImbalanceFull
