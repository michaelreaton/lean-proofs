import BlockTower.BlockTowerCheck

/-!
# The analytic range `N ≥ 256`

For `N ≥ 256` an explicit competitor of height 27 scores above `9/2`; the complete-pair
bound gives `4k ≤ N`; the deletion inequality at index 9 forces `t 1 > 247/200`, hence
`t 4 > 8`, and nondecreasing increments rule out a tower on any shield `j ≥ 4`; for
`j ≤ 3` the prefix of offsets is below `3/2`, so the tower centre is beyond `1` and the
global moment is positive.
-/

namespace BlockTower

open Finset

/-- Competitor at `N = 256`: `t_i = 256 i (i+3) / 810`, `0 ≤ i ≤ 27`. -/
def comp256 : List ℚ := (List.range 28).map fun i => 256 * i * (i + 3) / 810

lemma comp256_ok : compOK 256 comp256 = true := by decide +kernel

lemma comp256_score : (9 / 2 : ℚ) < compScore comp256 := by decide +kernel

lemma comp256_len : comp256.length = 28 := by simp [comp256]

/-- The competitor raised to total load `N ≥ 256`. -/
noncomputable def compN (N : ℕ) (n : ℕ) : ℝ :=
  if n < 27 then ((comp256.getD n 0 : ℚ) : ℝ) else N

lemma compN_spec (N : ℕ) (hN : 256 ≤ N) :
    Admissible N 27 (compN N) ∧ (9 / 2 : ℝ) < score 27 (compN N) := by
  obtain ⟨hadm, hsc⟩ := compOK_sound comp256_ok
  rw [comp256_len] at hadm hsc
  simp only [show 28 - 1 = 27 by rfl] at hadm hsc
  set t0 : ℕ → ℝ := fun n => ((comp256.getD n 0 : ℚ) : ℝ)
  have hN' : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have h27 : t0 27 = 256 := by have := hadm.2.2.1; simpa using this
  have hagree : ∀ n, n < 27 → compN N n = t0 n := fun n hn => by simp [compN, hn, t0]
  have h27' : compN N 27 = N := by simp [compN]
  refine ⟨⟨by norm_num, ?_, h27', ?_⟩, ?_⟩
  · rw [hagree 0 (by norm_num)]; exact hadm.2.1
  · intro r hr1 hrk
    rcases lt_or_eq_of_le hrk with hlt | heq
    · rw [hagree r hlt, hagree (r - 1) (by omega)]; exact hadm.incr hr1 hrk
    · subst heq
      rw [h27', hagree 26 (by norm_num)]
      have := hadm.incr (i := 27) (by norm_num) le_rfl
      simp only [show 27 - 1 = 26 by rfl] at this
      linarith
  · have hcs : ((9 / 2 : ℚ) : ℝ) < ((compScore comp256 : ℚ) : ℝ) := by exact_mod_cast comp256_score
    rw [← hsc] at hcs
    have : score 27 t0 ≤ score 27 (compN N) := by
      rw [score_eq_range, score_eq_range, Finset.sum_range_succ _ 26, Finset.sum_range_succ _ 26]
      have hfirst : ∑ x ∈ range 26, offset t0 (x + 1) = ∑ x ∈ range 26, offset (compN N) (x + 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_range] at hx
        unfold offset
        rw [hagree (x + 1) (by omega), hagree (x + 1 - 1) (by omega)]
      rw [hfirst]
      apply add_le_add le_rfl
      unfold offset
      simp only [show 26 + 1 = 27 by rfl, show 27 - 1 = 26 by rfl]
      rw [h27', h27, hagree 26 (by norm_num)]
      have h26 : 0 ≤ t0 26 := hadm.nonneg (by norm_num)
      have : (t0 26 + 1 / 2) / (N : ℝ) ≤ (t0 26 + 1 / 2) / 256 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hN'
      linarith
    push_cast at hcs
    linarith

/-! ## Facts at an optimum -/

lemma Admissible.offset_nonneg' {N k : ℕ} {t : ℕ → ℝ} (hadm : Admissible N k t) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) : 0 ≤ offset t i := by
  unfold offset
  have p0 : 0 < t i := hadm.pos hi1 hik
  have := hadm.incr hi1 hik
  rw [sub_nonneg, div_le_one p0]
  linarith

/-- Deletion in ratio form: `2 (r_i - 1)² (t_{i-1} + 1/2) ≥ 1`. -/
lemma Optimal.del_ratio {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) :
    1 ≤ 2 * (ratio t i - 1) ^ 2 * (t (i - 1) + 1 / 2) := by
  have hadm := ht.1
  have hs : 0 < t (i - 1) + 1 / 2 := by linarith [hadm.nonneg (i := i - 1) (by omega)]
  have p0 : 0 < t i := hadm.pos hi1 hik.le
  obtain ⟨e1, -⟩ := stat_next (ht.stationary hN) (fun n hn => hadm.nonneg hn) hadm.2.1 hi1 hik
  have hdel := ht.deletion hi1 hik
  set s := t (i - 1) + 1 / 2 with hsdef
  set r := ratio t i with hr
  have hti : t i = r * s := by
    rw [hr]; unfold ratio; rw [← hsdef]; field_simp
  have hm : t (i - 1) = s - 1 / 2 := by rw [hsdef]; ring
  rw [e1, hti, hm] at hdel
  have hrs : 0 < r * s := by rw [← hti]; exact p0
  have key : r * s * 1 ≤ r * s * (2 * (r - 1) ^ 2 * s) := by nlinarith
  exact le_of_mul_le_mul_left key hrs

lemma Optimal.incr_mono {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) : t i - t (i - 1) ≤ t (i + 1) - t i := by
  have hadm := ht.1
  have hd := ht.del_ratio hN hi1 hik
  have hs : 0 < t (i - 1) + 1 / 2 := by linarith [hadm.nonneg (i := i - 1) (by omega)]
  obtain ⟨e1, -⟩ := stat_next (ht.stationary hN) (fun n hn => hadm.nonneg hn) hadm.2.1 hi1 hik
  set s := t (i - 1) + 1 / 2 with hsdef
  set r := ratio t i with hr
  have hti : t i = r * s := by
    rw [hr]; unfold ratio; rw [← hsdef]; field_simp
  have hm : t (i - 1) = s - 1 / 2 := by rw [hsdef]; ring
  rw [e1, hti, hm]
  nlinarith

/-- `x_{j+1} = -1 + F_k(t) - ∑_{i ≤ j} d_i`. -/
lemma spineX_succ_eq (k : ℕ) (t : ℕ → ℝ) {j : ℕ} (hjk : j ≤ k) :
    spineX k t (j + 1) = -1 + score k t - ∑ i ∈ Icc 1 j, offset t i := by
  unfold spineX score
  have e1 : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n => by ext s; simp; omega
  have e2 : Icc (j + 1) k = Ioc j k := by ext s; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e1, e1, e2, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le j) hjk]
  ring

/-- Prefix bound from an upper box at `B`. -/
def prefixU (B : ℚ) (j : ℕ) : ℚ := lsum (fun r => 1 - 1 / (stepU^[r] (B, 2 * B)).2) j

lemma prefix_le {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) (hN : 3 ≤ N) {B : ℚ}
    (hB : t 1 ≤ (B : ℝ)) {j : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Icc 1 j, offset t i ≤ ((prefixU B j : ℚ) : ℝ) := by
  have hadm := ht.1
  unfold prefixU
  rw [lsum_cast, sum_Icc_one]
  apply Finset.sum_le_sum
  intro r hr
  simp only [Finset.mem_range] at hr
  have hbox := (box_hi (ht.stationary hN) (fun n hn => hadm.nonneg hn) hadm.2.1 hB r
    (by omega)).2
  have hs : 0 < t r + 1 / 2 := by linarith [hadm.nonneg (i := r) (by omega)]
  have p0 : 0 < t (r + 1) := hadm.pos (by omega) (by omega)
  have hrat : 0 < ratio t (r + 1) := by
    unfold ratio; simp only [Nat.add_sub_cancel]; positivity
  have hoff : offset t (r + 1) = 1 - 1 / ratio t (r + 1) := by
    unfold offset ratio; simp only [Nat.add_sub_cancel]; rw [one_div_div]
  rw [hoff]
  push_cast
  have : 1 / ((stepU^[r] (B, 2 * B)).2 : ℝ) ≤ 1 / ratio t (r + 1) :=
    one_div_le_one_div_of_le hrat hbox
  linarith

/-! ## Numerical facts (kernel-checked) -/

lemma num_hi_small : ∀ i < 9, (stepU^[i] (247 / 200, 2 * (247 / 200))).1 < 30 := by
  decide +kernel

lemma num_del9 :
    ((stepU^[8] (247 / 200, 2 * (247 / 200))).2 - 1) ^ 2 *
      ((stepU^[7] (247 / 200, 2 * (247 / 200))).1 + 1 / 2) < 1 / 2 := by
  decide +kernel

lemma num_t4 : 8 < (stepD^[3] (247 / 200, 2 * (247 / 200))).1 := by decide +kernel

lemma num_t2 : 4 < (stepD^[1] (3 / 2, 2 * (3 / 2))).1 := by decide +kernel

lemma num_t3 : 6 < (stepD^[2] (13 / 10, 2 * (13 / 10))).1 := by decide +kernel

lemma num_prefix1 : prefixU 2 1 < 3 / 2 := by decide +kernel

lemma num_prefix2 : prefixU (3 / 2) 2 < 3 / 2 := by decide +kernel

lemma num_prefix3 : prefixU (13 / 10) 3 < 3 / 2 := by decide +kernel

/-! ## The tail theorem -/

theorem tail_noTower (N : ℕ) (hN : 256 ≤ N) : NoSingleTower N (fun _ => True) := by
  intro k t hopt hV j hj1 hjk _ ⟨y, c, p, u, τ, htow⟩
  have S : Scenario N k j t y c p u τ := ⟨hopt, by omega, hV, hj1, hjk, htow⟩
  have hadm := hopt.1
  have hN3 : 3 ≤ N := by omega
  have hN' : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hst := S.hst
  have hnn := S.hnn
  have ht0 := S.t0
  -- the score exceeds 9/2
  obtain ⟨cadm, csc⟩ := compN_spec N hN
  have hz : (9 / 2 : ℝ) < score k t := lt_of_lt_of_le csc (hopt.2 27 _ cadm)
  -- 4k ≤ N
  have h4k : 4 * k ≤ N := by
    by_contra hc
    push Not at hc
    have hk65 : 65 ≤ k := by omega
    set m0 := k / 2
    have hpb := hopt.pair_bound m0 (by omega)
    have hmono := hadm.mono (i := 2 * m0) (m := k) (by omega) le_rfl
    rw [S.tk] at hmono
    have hm32 : (32 : ℝ) ≤ m0 := by exact_mod_cast (show 32 ≤ m0 by omega)
    have hkm : (k : ℝ) ≤ 2 * m0 + 1 := by exact_mod_cast (show k ≤ 2 * m0 + 1 by omega)
    have hc' : (N : ℝ) < 4 * k := by exact_mod_cast hc
    nlinarith
  have h4k' : (4 * k : ℝ) ≤ N := by exact_mod_cast h4k
  -- t 1 > 247/200
  have ht1 : ((247 / 200 : ℚ) : ℝ) < t 1 := by
    by_contra hc
    push Not at hc
    have hbox := box_hi hst hnn ht0 hc
    by_cases hk9 : k ≤ 9
    · have := (hbox (k - 1) (by omega)).1
      rw [show k - 1 + 1 = k by omega, S.tk] at this
      have h30 : ((stepU^[k - 1] (247 / 200, 2 * (247 / 200))).1 : ℝ) < 30 := by
        exact_mod_cast num_hi_small (k - 1) (by omega)
      linarith
    · have hd := hopt.del_ratio hN3 (i := 9) (by norm_num) (by omega)
      have hr9 := (hbox 8 (by omega)).2
      have ht8 := (hbox 7 (by omega)).1
      simp only [show 8 + 1 = 9 by rfl, show 7 + 1 = 8 by rfl, show 9 - 1 = 8 by rfl] at hr9 ht8 hd
      have hr1 : 1 ≤ ratio t 9 := by
        unfold ratio
        simp only [show 9 - 1 = 8 by rfl]
        have := hadm.incr (i := 9) (by norm_num) (by omega)
        simp only [show 9 - 1 = 8 by rfl] at this
        have hs : 0 < t 8 + 1 / 2 := by linarith [hnn 8 (by omega)]
        rw [le_div_iff₀ hs]; linarith
      have hs8 : 0 ≤ t 8 + 1 / 2 := by linarith [hnn 8 (by omega)]
      have hnum : ((((stepU^[8] (247 / 200, 2 * (247 / 200))).2 - 1) ^ 2 *
          ((stepU^[7] (247 / 200, 2 * (247 / 200))).1 + 1 / 2) : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
        exact_mod_cast num_del9
      push_cast at hnum
      have hsq : (ratio t 9 - 1) ^ 2 ≤
          (((stepU^[8] (247 / 200, 2 * (247 / 200))).2 : ℝ) - 1) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) (by linarith)
      have := mul_le_mul hsq (show t 8 + 1 / 2 ≤
          ((stepU^[7] (247 / 200, 2 * (247 / 200))).1 : ℝ) + 1 / 2 by linarith)
        hs8 (sq_nonneg _)
      nlinarith
  -- j ≤ 3
  have hj3 : j ≤ 3 := by
    by_contra hc
    push Not at hc
    have hlo := box_lo hst hnn ht0 (A := 247 / 200) (by norm_num) ht1.le 3 (by omega)
    have h4 : (8 : ℝ) < t 4 := by
      have : (8 : ℝ) < ((stepD^[3] (247 / 200, 2 * (247 / 200))).1 : ℝ) := by
        exact_mod_cast num_t4
      linarith [hlo.1]
    -- nondecreasing increments from index 1 to k
    have hmono : ∀ i, 1 ≤ i → i < k → t i - t (i - 1) ≤ t (i + 1) - t i :=
      fun i h1 h2 => hopt.incr_mono hN3 h1 h2
    have m1 := hmono 1 le_rfl (by omega)
    have m2 := hmono 2 (by norm_num) (by omega)
    have m3 := hmono 3 (by norm_num) (by omega)
    simp only [show 1 - 1 = 0 by rfl, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
      show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl, show 3 + 1 = 4 by rfl, ht0] at m1 m2 m3
    have hd4 : 2 < t 4 - t 3 := by linarith
    have hdm : ∀ m, 4 ≤ m → m ≤ k → 2 < t m - t (m - 1) := by
      intro m hm hmk
      induction m, hm using Nat.le_induction with
      | base => simpa using hd4
      | succ n hn ih =>
        have := hmono n (by omega) (by omega)
        have := ih (by omega)
        simp only [Nat.add_sub_cancel]; linarith
    have htm : ∀ m, 4 ≤ m → m ≤ k → 2 * (m : ℝ) < t m := by
      intro m hm hmk
      induction m, hm using Nat.le_induction with
      | base => norm_num; linarith
      | succ n hn ih =>
        have := hdm (n + 1) (by omega) hmk
        have := ih (by omega)
        simp only [Nat.add_sub_cancel] at *
        push_cast; linarith
    have := htm j (by omega) hjk.le
    have := tension htow hj1 hjk S.tk j hj1 le_rfl
    linarith
  -- prefix of offsets below 3/2
  have hpre : ∑ i ∈ Icc 1 j, offset t i < 3 / 2 := by
    have ten := tension htow hj1 hjk S.tk
    interval_cases j
    · have := prefix_le hopt hN3 (B := 2) (by push_cast; exact S.t1_le) (j := 1) (by omega)
      have h := num_prefix1
      have h' : ((prefixU 2 1 : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at h'; linarith
    · have hB : t 1 ≤ ((3 / 2 : ℚ) : ℝ) := by
        by_contra hc; push Not at hc
        have hlo := box_lo hst hnn ht0 (A := 3 / 2) (by norm_num) hc.le 1 (by omega)
        have : (4 : ℝ) < ((stepD^[1] (3 / 2, 2 * (3 / 2))).1 : ℝ) := by exact_mod_cast num_t2
        have := ten 2 (by norm_num) le_rfl
        push_cast at this
        linarith [hlo.1]
      have := prefix_le hopt hN3 hB (j := 2) (by omega)
      have h' : ((prefixU (3 / 2) 2 : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast num_prefix2
      push_cast at h'; linarith
    · have hB : t 1 ≤ ((13 / 10 : ℚ) : ℝ) := by
        by_contra hc; push Not at hc
        have hlo := box_lo hst hnn ht0 (A := 13 / 10) (by norm_num) hc.le 2 (by omega)
        have : (6 : ℝ) < ((stepD^[2] (13 / 10, 2 * (13 / 10))).1 : ℝ) := by exact_mod_cast num_t3
        have := ten 3 (by norm_num) le_rfl
        push_cast at this
        linarith [hlo.1]
      have := prefix_le hopt hN3 hB (j := 3) (by omega)
      have h' : ((prefixU (13 / 10) 3 : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast num_prefix3
      push_cast at h'; linarith
  -- the tower centre is beyond 1
  obtain ⟨hy, hc, hp, hm, -⟩ := htow
  have hxj := spineX_succ_eq k t hjk.le
  have hp1 : 1 < p := by
    have := hy j hj1 hjk
    linarith
  -- every spine edge is at least -1
  have hx : ∀ i, 1 ≤ i → -1 ≤ spineX k t i := by
    intro i hi
    unfold spineX
    have : 0 ≤ ∑ s ∈ Icc i k, offset t s := by
      apply Finset.sum_nonneg
      intro s hs
      simp only [Finset.mem_Icc] at hs
      exact hadm.offset_nonneg' (by omega) hs.2
    linarith
  have hx1 : spineX k t 1 = -1 + score k t := rfl
  have hk1 : 1 ≤ k := by omega
  have s1 : -(k : ℝ) / 2 ≤ ∑ i ∈ Icc 1 k, (spineX k t i + 1 / 2) := by
    have : ∑ i ∈ Icc 1 k, (-1 / 2 : ℝ) ≤ ∑ i ∈ Icc 1 k, (spineX k t i + 1 / 2) := by
      apply Finset.sum_le_sum; intro i hi; simp only [Finset.mem_Icc] at hi
      linarith [hx i hi.1]
    simp at this; linarith
  have s2 : -3 * ((k : ℝ) - 1) / 2 ≤ ∑ i ∈ Icc 1 (k - 1), (y i + 1 / 2) := by
    have : ∑ i ∈ Icc 1 (k - 1), (-3 / 2 : ℝ) ≤ ∑ i ∈ Icc 1 (k - 1), (y i + 1 / 2) := by
      apply Finset.sum_le_sum; intro i hi; simp only [Finset.mem_Icc] at hi
      linarith [hx (i + 1) (by omega), hy i hi.1 (by omega)]
    simp [Nat.cast_sub hk1] at this; linarith
  have hVpos : (0 : ℝ) < (N : ℝ) - 2 * k := by linarith
  have hVp : ((N : ℝ) - 2 * k) * 1 ≤ ((N : ℝ) - 2 * k) * p :=
    mul_le_mul_of_nonneg_left hp1.le hVpos.le
  linarith

end BlockTower
