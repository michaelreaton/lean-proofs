import BlockTower.BlockTowerStatement

/-!
# Consequences of optimality: deletion, perturbation and stationarity

For an optimal load sequence (`Optimal N k t`, `N ≥ 3`):
* deletion of an intermediate load does not improve the score, which gives
  `(2Δ_i - 1) Δ_{i+1} ≥ t_i` (`Optimal.deletion`);
* every increment is strictly larger than one (`Optimal.incr_gt`);
* the loads satisfy the stationarity recurrence `t_{i+1} (t_{i-1} + 1/2) = t_i²`
  for `1 ≤ i < k` (`Optimal.stationary`).
-/

namespace BlockTower

open Finset

lemma score_eq_range (k : ℕ) (t : ℕ → ℝ) :
    score k t = ∑ r ∈ range k, offset t (r + 1) := by
  unfold score
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma Admissible.ge_nat {N k : ℕ} {t : ℕ → ℝ} (h : Admissible N k t) :
    ∀ i, i ≤ k → (i : ℝ) ≤ t i := by
  intro i
  induction i with
  | zero => intro _; simp [h.2.1]
  | succ n ih =>
    intro hn
    have h1 := h.2.2.2 (n + 1) (by omega) hn
    simp only [Nat.add_sub_cancel] at h1
    have := ih (by omega)
    push_cast
    linarith

lemma Admissible.pos {N k : ℕ} {t : ℕ → ℝ} (h : Admissible N k t) {i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) : 0 < t i := by
  have := h.ge_nat i hik
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  linarith

lemma Admissible.nonneg {N k : ℕ} {t : ℕ → ℝ} (h : Admissible N k t) {i : ℕ}
    (hik : i ≤ k) : 0 ≤ t i := by
  have := h.ge_nat i hik
  have : (0 : ℝ) ≤ i := by exact_mod_cast Nat.zero_le i
  linarith

lemma Admissible.incr {N k : ℕ} {t : ℕ → ℝ} (h : Admissible N k t) {i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) : t (i - 1) + 1 ≤ t i := h.2.2.2 i hi hik

lemma Admissible.mono {N k : ℕ} {t : ℕ → ℝ} (h : Admissible N k t) {i m : ℕ}
    (him : i ≤ m) (hmk : m ≤ k) : t i ≤ t m := by
  induction m, him using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    have h1 := h.incr (i := n + 1) (by omega) hmk
    simp only [Nat.add_sub_cancel] at h1
    have := ih (by omega)
    linarith

/-! ## Perturbing one load -/

lemma offset_update_ne (t : ℕ → ℝ) (i : ℕ) (v : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hri : r ≠ i)
    (hri1 : r ≠ i + 1) : offset (Function.update t i v) r = offset t r := by
  unfold offset
  rw [Function.update_of_ne hri, Function.update_of_ne (by omega)]

lemma score_update_sub_offsets (k : ℕ) (t : ℕ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k)
    (v : ℝ) :
    score k (Function.update t i v) - score k t =
      (offset (Function.update t i v) i - offset t i)
        + (offset (Function.update t i v) (i + 1) - offset t (i + 1)) := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_add_of_mem i (i + 1)
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · omega
  · intro r hr hne
    simp only [Finset.mem_Icc] at hr
    rw [offset_update_ne t i v r hr.1 hne.1 hne.2, sub_self]

lemma score_update_sub (k : ℕ) (t : ℕ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k) (h : ℝ)
    (h0 : t i ≠ 0) (h1 : t i + h ≠ 0) (h2 : t (i + 1) ≠ 0) :
    score k (Function.update t i (t i + h)) - score k t =
      h * ((t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + h)) /
        (t i * (t i + h) * t (i + 1)) := by
  rw [score_update_sub_offsets k t i hi1 hik]
  unfold offset
  have e1 : i - 1 ≠ i := by omega
  have e2 : i + 1 ≠ i := by omega
  simp only [Function.update_self, Function.update_of_ne e1, Function.update_of_ne e2,
    Nat.add_sub_cancel]
  field_simp
  ring

lemma Admissible.update {N k : ℕ} {t : ℕ → ℝ} (ht : Admissible N k t) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i < k) {h : ℝ} (hA : t (i - 1) + 1 ≤ t i + h) (hB : t i + h + 1 ≤ t (i + 1)) :
    Admissible N k (Function.update t i (t i + h)) := by
  refine ⟨ht.1, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact ht.2.1
  · rw [Function.update_of_ne (by omega)]; exact ht.2.2.1
  · intro r hr1 hrk
    by_cases hri : r = i
    · subst hri
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact hA
    by_cases hri1 : r = i + 1
    · subst hri1
      rw [Nat.add_sub_cancel, Function.update_self, Function.update_of_ne (by omega)]
      exact hB
    · rw [Function.update_of_ne hri, Function.update_of_ne (by omega)]
      exact ht.incr hr1 hrk

/-- At an optimum, moving load `t i` by `h` (keeping admissibility) does not gain. -/
lemma Optimal.gain_le {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i < k) {h : ℝ} (hA : t (i - 1) + 1 ≤ t i + h) (hB : t i + h + 1 ≤ t (i + 1)) :
    h * ((t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + h)) ≤ 0 := by
  have hadm := ht.1
  have p0 : 0 < t i := hadm.pos hi1 hik.le
  have pm : 0 ≤ t (i - 1) := hadm.nonneg (by omega)
  have p1 : 0 < t i + h := by linarith
  have p2 : 0 < t (i + 1) := hadm.pos (by omega) hik
  have hle := ht.2 k _ (hadm.update hi1 hik hA hB)
  have hd := score_update_sub k t i hi1 hik h p0.ne' p1.ne' p2.ne'
  have hneg : h * ((t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + h)) /
      (t i * (t i + h) * t (i + 1)) ≤ 0 := by linarith
  have hden : 0 < t i * (t i + h) * t (i + 1) := by positivity
  by_contra hc
  push Not at hc
  have := div_pos hc hden
  linarith

/-- If `F_i > 0` and the next increment has slack, moving `t i` up gains. -/
lemma Optimal.F_le_of_slack_up {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) (hs : t i + 1 < t (i + 1)) :
    (t (i - 1) + 1 / 2) * t (i + 1) - t i ^ 2 ≤ 0 := by
  by_contra hc
  push Not at hc
  set F := (t (i - 1) + 1 / 2) * t (i + 1) - t i ^ 2 with hF
  have p0 : 0 < t i := ht.1.pos hi1 hik.le
  set h := min (t (i + 1) - t i - 1) (F / (2 * t i)) with hh
  have hpos : 0 < h := lt_min (by linarith) (by positivity)
  have h1 : h ≤ t (i + 1) - t i - 1 := min_le_left _ _
  have h2 : h ≤ F / (2 * t i) := min_le_right _ _
  have hA : t (i - 1) + 1 ≤ t i + h := by have := ht.1.incr hi1 hik.le; linarith
  have hB : t i + h + 1 ≤ t (i + 1) := by linarith
  have hg := ht.gain_le hi1 hik hA hB
  have h3 : t i * h ≤ F / 2 := by
    have := mul_le_mul_of_nonneg_left h2 p0.le
    rw [show t i * (F / (2 * t i)) = F / 2 by field_simp] at this
    exact this
  have : 0 < h * ((t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + h)) := by
    apply mul_pos hpos
    nlinarith
  linarith

/-- If `F_i < 0` and the increment at `i` has slack, moving `t i` down gains. -/
lemma Optimal.F_ge_of_slack_down {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) (hs : t (i - 1) + 1 < t i) :
    0 ≤ (t (i - 1) + 1 / 2) * t (i + 1) - t i ^ 2 := by
  by_contra hc
  push Not at hc
  set F := (t (i - 1) + 1 / 2) * t (i + 1) - t i ^ 2 with hF
  have p0 : 0 < t i := ht.1.pos hi1 hik.le
  set g := min (t i - t (i - 1) - 1) (-F / (2 * t i)) with hg
  have gpos : 0 < g := lt_min (by linarith) (by
    apply div_pos (by linarith) (by positivity))
  have g1 : g ≤ t i - t (i - 1) - 1 := min_le_left _ _
  have g2 : g ≤ -F / (2 * t i) := min_le_right _ _
  have hA : t (i - 1) + 1 ≤ t i + -g := by linarith
  have hB : t i + -g + 1 ≤ t (i + 1) := by
    have := ht.1.incr (i := i + 1) (by omega) hik
    simp only [Nat.add_sub_cancel] at this
    linarith
  have hgain := ht.gain_le hi1 hik hA hB
  have h3 : t i * g ≤ -F / 2 := by
    have := mul_le_mul_of_nonneg_left g2 p0.le
    rw [show t i * (-F / (2 * t i)) = -F / 2 by field_simp] at this
    exact this
  have : 0 < -g * ((t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + -g)) := by
    have : (t (i - 1) + 1 / 2) * t (i + 1) - t i * (t i + -g) = F + t i * g := by
      rw [hF]; ring
    rw [this]
    apply mul_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith

/-! ## Deleting one load -/

/-- Delete the load at index `i`. -/
def deleteAt (t : ℕ → ℝ) (i n : ℕ) : ℝ := if n < i then t n else t (n + 1)

lemma deleteAt_lt (t : ℕ → ℝ) {i n : ℕ} (h : n < i) : deleteAt t i n = t n := by
  simp [deleteAt, h]

lemma deleteAt_ge (t : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) : deleteAt t i n = t (n + 1) := by
  simp [deleteAt, Nat.not_lt.mpr h]

lemma Admissible.deleteAt {N k : ℕ} {t : ℕ → ℝ} (ht : Admissible N k t) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) : Admissible N (k - 1) (deleteAt t i) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [deleteAt_lt t (show 0 < i by omega)]; exact ht.2.1
  · rw [deleteAt_ge t (show i ≤ k - 1 by omega), show k - 1 + 1 = k by omega]
    exact ht.2.2.1
  · intro r hr1 hrk
    by_cases hri : r < i
    · rw [deleteAt_lt t hri, deleteAt_lt t (by omega)]; exact ht.incr hr1 (by omega)
    by_cases hreq : r = i
    · subst hreq
      rw [deleteAt_ge t le_rfl, deleteAt_lt t (by omega)]
      have a1 := ht.incr hr1 (by omega)
      have a2 := ht.incr (i := r + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at a2
      linarith
    · rw [deleteAt_ge t (by omega), deleteAt_ge t (by omega), show r - 1 + 1 = r by omega]
      have := ht.incr (i := r + 1) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel] using this

lemma score_deleteAt (k : ℕ) (t : ℕ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k) :
    score (k - 1) (deleteAt t i) =
      score k t - offset t i - offset t (i + 1) + (1 - (t (i - 1) + 1 / 2) / t (i + 1)) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = i' + 2 + m := ⟨k - i' - 2, by omega⟩
  rw [score_eq_range, score_eq_range, show i' + 2 + m - 1 = i' + 1 + m by omega,
    Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hA : ∑ x ∈ range i', offset (deleteAt t (i' + 1)) (x + 1) =
      ∑ x ∈ range i', offset t (x + 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_range] at hx
    simp only [offset, Nat.add_sub_cancel, deleteAt_lt t (show x + 1 < i' + 1 by omega),
      deleteAt_lt t (show x < i' + 1 by omega)]
  have hB : ∑ x ∈ range m, offset (deleteAt t (i' + 1)) (i' + 1 + x + 1) =
      ∑ x ∈ range m, offset t (i' + 2 + x + 1) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [offset, deleteAt_ge t (show i' + 1 ≤ i' + 1 + x + 1 by omega),
      deleteAt_ge t (show i' + 1 ≤ i' + 1 + x + 1 - 1 by omega)]
    rw [show i' + 1 + x + 1 - 1 + 1 = i' + 2 + x + 1 - 1 by omega,
      show i' + 1 + x + 1 + 1 = i' + 2 + x + 1 by omega]
  have hC : offset (deleteAt t (i' + 1)) (i' + 1) = 1 - (t i' + 1 / 2) / t (i' + 2) := by
    simp only [offset, Nat.add_sub_cancel, deleteAt_ge t (le_refl (i' + 1)),
      deleteAt_lt t (show i' < i' + 1 by omega)]
  rw [hA, hB, hC]
  simp only [Nat.add_sub_cancel, show i' + 1 + 1 = i' + 2 by omega]
  ring

/-- The deletion inequality `(2Δ_i - 1) Δ_{i+1} ≥ t_i` at an optimum. -/
lemma Optimal.deletion {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i < k) :
    t i ≤ (2 * (t i - t (i - 1)) - 1) * (t (i + 1) - t i) := by
  have hle := ht.2 (k - 1) _ (ht.1.deleteAt hi1 hik)
  rw [score_deleteAt k t i hi1 hik] at hle
  have p0 : 0 < t i := ht.1.pos hi1 hik.le
  have p2 : 0 < t (i + 1) := ht.1.pos (by omega) hik
  have key : 0 ≤ offset t i + offset t (i + 1) - (1 - (t (i - 1) + 1 / 2) / t (i + 1)) := by
    linarith
  unfold offset at key
  simp only [Nat.add_sub_cancel] at key
  have e : (1 - (t (i - 1) + 1 / 2) / t i) + (1 - (t i + 1 / 2) / t (i + 1))
      - (1 - (t (i - 1) + 1 / 2) / t (i + 1)) =
      ((2 * (t i - t (i - 1)) - 1) * (t (i + 1) - t i) - t i) / (2 * t i * t (i + 1)) := by
    field_simp
    ring
  rw [e] at key
  have hden : 0 < 2 * t i * t (i + 1) := by positivity
  have := (div_nonneg_iff.mp key)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-! ## Strict increments and stationarity -/

lemma Optimal.incr_lt_of_lt {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) :
    ∀ i, 1 ≤ i → i < k → t (i - 1) + 1 < t i := by
  have hadm := ht.1
  -- a unit increment below the top propagates upwards
  have prop : ∀ i, 1 ≤ i → i < k → t i = t (i - 1) + 1 → t (i + 1) = t i + 1 := by
    intro i hi1 hik heq
    by_contra hne
    have hnext := hadm.incr (i := i + 1) (by omega) hik
    simp only [Nat.add_sub_cancel] at hnext
    have hs : t i + 1 < t (i + 1) := lt_of_le_of_ne hnext (Ne.symm hne)
    have hF := ht.F_le_of_slack_up hi1 hik hs
    have p1 : (1 : ℝ) ≤ t i := by
      have := hadm.ge_nat i hik.le
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith
    have hm : t (i - 1) = t i - 1 := by linarith
    rw [hm] at hF
    nlinarith
  intro i hi1 hik
  by_contra hc
  push Not at hc
  have heq : t i = t (i - 1) + 1 := le_antisymm hc (hadm.incr hi1 hik.le)
  -- all increments from i to k are units
  have hall : ∀ m, i ≤ m → m ≤ k → t m = t (m - 1) + 1 := by
    intro m him hmk
    induction m, him using Nat.le_induction with
    | base => exact heq
    | succ n hn ih =>
      have := prop n (by omega) (by omega) (ih (by omega))
      simp only [Nat.add_sub_cancel]; exact this
  have hk1 := hall (k - 1) (by omega) (by omega)
  have hk := hall k (by omega) le_rfl
  have hdel := ht.deletion (i := k - 1) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at hdel
  rw [hk, hk1] at hdel
  have h1 : t (k - 1) ≤ 1 := by
    rw [hk1]; nlinarith
  have hN' : t k = N := hadm.2.2.1
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : t k = t (k - 1) + 1 := hk
  linarith

lemma Optimal.incr_gt {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) :
    ∀ i, 1 ≤ i → i ≤ k → t (i - 1) + 1 < t i := by
  have hadm := ht.1
  intro i hi1 hik
  rcases lt_or_eq_of_le hik with hlt | heq
  · exact ht.incr_lt_of_lt hN i hi1 hlt
  subst heq
  by_contra hc
  push Not at hc
  have hunit : t i = t (i - 1) + 1 := le_antisymm hc (hadm.incr hi1 le_rfl)
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · -- i = 1: t 1 = 1 but t 1 = N
    have : i = 1 := by omega
    subst this
    have h0 := hadm.2.1
    have hN' := hadm.2.2.1
    simp at hunit
    rw [h0] at hunit
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · have hprev := ht.incr_lt_of_lt hN (i - 1) (by omega) (by omega)
    have hdel := ht.deletion (i := i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at hdel
    have hF := ht.F_ge_of_slack_down (i := i - 1) (by omega) (by omega) hprev
    rw [show i - 1 + 1 = i by omega] at hF
    have p1 : 1 < t (i - 1) := by
      have := hadm.nonneg (i := i - 1 - 1) (by omega)
      linarith
    rw [hunit] at hdel hF
    nlinarith

theorem Optimal.stationary {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) :
    ∀ i, 1 ≤ i → i < k → t (i + 1) * (t (i - 1) + 1 / 2) = t i ^ 2 := by
  intro i hi1 hik
  have h1 := ht.F_le_of_slack_up hi1 hik (by
    have := ht.incr_gt hN (i + 1) (by omega) hik
    simpa only [Nat.add_sub_cancel] using this)
  have h2 := ht.F_ge_of_slack_down hi1 hik (ht.incr_gt hN i hi1 hik.le)
  linarith

end BlockTower
