import BlockTower.BlockTowerForces

/-!
# A certificate checker for the finite range and its soundness

Exact rational arithmetic with outward rounding at `10⁻³²`.  For a given `N` the
certificate is a competitor load sequence (an admissible rational sequence whose exact
score is computed) and, for every height `k = 2, 3, …, K - 1`, a hint `m` for the
initial load `t 1`, bracketed in `[max 1 (m - 2·10⁻¹²), min 2 (m + 2·10⁻¹²)]`.
Heights `k ≥ K` are excluded by the complete-pair bound `t (2m) ≥ m (m+1) / 2`
(from the deletion inequality) with `m = ⌊K/2⌋`.  A height is excluded by: the bracket and range of `t k`, an increment
below one, the score bound against the competitor, or, for each admissible shield
`j`, tension (`t j > 2j`), the global moment, or the backward cut recursion.
-/

namespace BlockTower

open Finset

/-! ## Rounding -/

/-- Round down at `10⁻³²`. -/
def rdD (q : ℚ) : ℚ := (⌊q * 10 ^ 32⌋ : ℚ) / 10 ^ 32

/-- Round up at `10⁻³²`. -/
def rdU (q : ℚ) : ℚ := (⌈q * 10 ^ 32⌉ : ℚ) / 10 ^ 32

lemma rdD_le (q : ℚ) : rdD q ≤ q := by
  unfold rdD; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_rdU (q : ℚ) : q ≤ rdU q := by
  unfold rdU; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

lemma rdD_nonneg {q : ℚ} (h : 0 ≤ q) : 0 ≤ rdD q := by
  unfold rdD
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (by positivity)

lemma rdD_le_real {q : ℚ} {x : ℝ} (h : (q : ℝ) ≤ x) : ((rdD q : ℚ) : ℝ) ≤ x :=
  le_trans (by exact_mod_cast rdD_le q) h

lemma le_rdU_real {q : ℚ} {x : ℝ} (h : x ≤ (q : ℝ)) : x ≤ ((rdU q : ℚ) : ℝ) :=
  le_trans h (by exact_mod_cast le_rdU q)

/-! ## Finite sums and orbits -/

/-- `lsum f n = f 0 + ⋯ + f (n-1)`, by structural recursion. -/
def lsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => lsum f n + f n

lemma lsum_cast (f : ℕ → ℚ) (n : ℕ) : ((lsum f n : ℚ) : ℝ) = ∑ r ∈ range n, (f r : ℝ) := by
  induction n with
  | zero => simp [lsum]
  | succ n ih => rw [lsum, Rat.cast_add, ih, Finset.sum_range_succ]

/-- The orbit `[a, f a, …, f^[n] a]`. -/
def orbit {α : Type} (f : α → α) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => a :: orbit f n (f a)

lemma orbit_getD {α : Type} (f : α → α) (d : α) :
    ∀ (n : ℕ) (a : α) (i : ℕ), i ≤ n → (orbit f n a).getD i d = f^[i] a := by
  intro n
  induction n with
  | zero => intro a i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    intro a i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [orbit, List.getD_cons_succ]
      rw [ih (f a) i (by omega), Function.iterate_succ_apply]

/-! ## The stationary box -/

def stepD (p : ℚ × ℚ) : ℚ × ℚ := (rdD (p.2 * p.1), rdD (p.2 * p.1 / (p.1 + 1 / 2)))

def stepU (p : ℚ × ℚ) : ℚ × ℚ := (rdU (p.2 * p.1), rdU (p.2 * p.1 / (p.1 + 1 / 2)))

/-- The ratio `r_i = t_i / (t_{i-1} + 1/2)`. -/
noncomputable def ratio (t : ℕ → ℝ) (i : ℕ) : ℝ := t i / (t (i - 1) + 1 / 2)

lemma frac_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (a + 1 / 2) ≤ b / (b + 1 / 2) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

section box
variable {k : ℕ} {t : ℕ → ℝ}
  (hst : ∀ i, 1 ≤ i → i < k → t (i + 1) * (t (i - 1) + 1 / 2) = t i ^ 2)
  (hnn : ∀ i, i ≤ k → 0 ≤ t i) (ht0 : t 0 = 0)
include hst hnn ht0

lemma stat_next {i : ℕ} (hi1 : 1 ≤ i) (hik : i < k) :
    t (i + 1) = ratio t i * t i ∧
      ratio t (i + 1) = ratio t i * (t i / (t i + 1 / 2)) := by
  have hpos : 0 < t (i - 1) + 1 / 2 := by linarith [hnn (i - 1) (by omega)]
  have hpos' : 0 < t i + 1 / 2 := by linarith [hnn i (by omega)]
  have e := hst i hi1 hik
  have h1 : t (i + 1) = ratio t i * t i := by
    unfold ratio
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', e, sq]
  refine ⟨h1, ?_⟩
  unfold ratio
  rw [Nat.add_sub_cancel, h1]
  unfold ratio
  ring

lemma ratio_one : ratio t 1 = 2 * t 1 := by
  unfold ratio; simp [ht0]; ring

lemma box_lo {A : ℚ} (hA0 : 0 ≤ A) (hA : (A : ℝ) ≤ t 1) :
    ∀ i, i + 1 ≤ k →
      ((stepD^[i] (A, 2 * A)).1 : ℝ) ≤ t (i + 1) ∧
      ((stepD^[i] (A, 2 * A)).2 : ℝ) ≤ ratio t (i + 1) ∧
      0 ≤ (stepD^[i] (A, 2 * A)).1 ∧ 0 ≤ (stepD^[i] (A, 2 * A)).2 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, zero_add]
    refine ⟨hA, ?_, hA0, by positivity⟩
    rw [ratio_one hst hnn ht0]; push_cast; linarith
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set q := stepD^[n] (A, 2 * A)
    obtain ⟨e1, e2⟩ := stat_next hst hnn ht0 (i := n + 1) (by omega) (by omega)
    have tn : 0 ≤ t (n + 1) := hnn (n + 1) (by omega)
    have q1 : (0 : ℝ) ≤ q.1 := by exact_mod_cast h3
    have q2 : (0 : ℝ) ≤ q.2 := by exact_mod_cast h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply rdD_le_real
      rw [e1]; push_cast
      exact mul_le_mul h2 h1 q1 (le_trans q2 h2)
    · apply rdD_le_real
      rw [e2]; push_cast
      rw [mul_div_assoc]
      apply mul_le_mul h2 (frac_mono q1 h1) (div_nonneg q1 (by linarith)) (le_trans q2 h2)
    · exact rdD_nonneg (mul_nonneg h4 h3)
    · exact rdD_nonneg (div_nonneg (mul_nonneg h4 h3) (by linarith))

lemma box_hi {B : ℚ} (hB : t 1 ≤ (B : ℝ)) :
    ∀ i, i + 1 ≤ k →
      t (i + 1) ≤ ((stepU^[i] (B, 2 * B)).1 : ℝ) ∧
      ratio t (i + 1) ≤ ((stepU^[i] (B, 2 * B)).2 : ℝ) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, zero_add]
    refine ⟨hB, ?_⟩
    rw [ratio_one hst hnn ht0]; push_cast; linarith
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set q := stepU^[n] (B, 2 * B)
    obtain ⟨e1, e2⟩ := stat_next hst hnn ht0 (i := n + 1) (by omega) (by omega)
    have tn : 0 ≤ t (n + 1) := hnn (n + 1) (by omega)
    have tm : 0 ≤ t n := hnn n (by omega)
    have rn : 0 ≤ ratio t (n + 1) := by
      unfold ratio; apply div_nonneg tn; simp only [Nat.add_sub_cancel]; linarith
    refine ⟨?_, ?_⟩
    · apply le_rdU_real
      rw [e1]; push_cast
      exact mul_le_mul h2 h1 tn (le_trans rn h2)
    · apply le_rdU_real
      rw [e2]; push_cast
      rw [mul_div_assoc]
      apply mul_le_mul h2 (frac_mono tn h1) (div_nonneg tn (by linarith)) (le_trans rn h2)

end box

/-! ## Bounds derived from a box -/

/-- Lower bound for `t i` from the lower orbit (exact at `0` and `k`). -/
def tLo (N k : ℕ) (lo : List (ℚ × ℚ)) (i : ℕ) : ℚ :=
  if i = 0 then 0 else if i = k then (N : ℚ) else (lo.getD (i - 1) (0, 0)).1

/-- Upper bound for `t i` from the upper orbit (exact at `0` and `k`). -/
def tHi (N k : ℕ) (hi : List (ℚ × ℚ)) (i : ℕ) : ℚ :=
  if i = 0 then 0 else if i = k then (N : ℚ) else (hi.getD (i - 1) (0, 0)).1

/-- Upper bound for the offset `d_i`. -/
def dU (tl th : ℕ → ℚ) (i : ℕ) : ℚ := rdU (1 - (tl (i - 1) + 1 / 2) / th i)

/-- Lower bound for the offset `d_i` (offsets are nonnegative). -/
def dL (tl th : ℕ → ℚ) (i : ℕ) : ℚ :=
  if 0 < tl i then max 0 (rdD (1 - (th (i - 1) + 1 / 2) / tl i)) else 0

/-- Lower bound for the spine edge `x_i`. -/
def xL (k : ℕ) (tl th : ℕ → ℚ) (i : ℕ) : ℚ := -1 + lsum (fun s => dL tl th (i + s)) (k + 1 - i)

/-- Upper bound for the spine edge `x_i`. -/
def xU (k : ℕ) (tl th : ℕ → ℚ) (i : ℕ) : ℚ := -1 + lsum (fun s => dU tl th (i + s)) (k + 1 - i)

lemma sum_Icc_eq_range (i k : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Icc i k, f s = ∑ r ∈ range (k + 1 - i), f (i + r) := by
  have : Icc i k = Ico i (k + 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]

section bounds
variable {N k : ℕ} {t : ℕ → ℝ} {tl th : ℕ → ℚ}
  (hadm : Admissible N k t)
  (htb : ∀ i, i ≤ k → (tl i : ℝ) ≤ t i ∧ t i ≤ (th i : ℝ))
include hadm htb

lemma offset_le_dU {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : offset t i ≤ (dU tl th i : ℝ) := by
  unfold dU offset
  apply le_rdU_real
  push_cast
  have p0 : 0 < t i := hadm.pos hi1 hik
  have pm : 0 ≤ t (i - 1) := hadm.nonneg (by omega)
  have a1 := (htb (i - 1) (by omega)).1
  have a2 := (htb i hik).2
  have hth : 0 < (th i : ℝ) := lt_of_lt_of_le p0 a2
  have : ((tl (i - 1) : ℝ) + 1 / 2) / th i ≤ (t (i - 1) + 1 / 2) / t i := by
    calc ((tl (i - 1) : ℝ) + 1 / 2) / th i ≤ (t (i - 1) + 1 / 2) / th i :=
          div_le_div_of_nonneg_right (by linarith) hth.le
      _ ≤ (t (i - 1) + 1 / 2) / t i :=
          div_le_div_of_nonneg_left (by linarith) p0 a2
  linarith

lemma offset_nonneg {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : 0 ≤ offset t i := by
  unfold offset
  have p0 : 0 < t i := hadm.pos hi1 hik
  have := hadm.incr hi1 hik
  rw [sub_nonneg, div_le_one p0]
  linarith

lemma dL_le_offset {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : (dL tl th i : ℝ) ≤ offset t i := by
  unfold dL
  split_ifs with hpos
  · push_cast
    apply max_le (offset_nonneg hadm htb hi1 hik)
    apply rdD_le_real
    unfold offset
    push_cast
    have p0 : 0 < t i := hadm.pos hi1 hik
    have pm : 0 ≤ t (i - 1) := hadm.nonneg (by omega)
    have a1 := (htb (i - 1) (by omega)).2
    have a2 := (htb i hik).1
    have htl : (0 : ℝ) < tl i := by exact_mod_cast hpos
    have : (t (i - 1) + 1 / 2) / t i ≤ ((th (i - 1) : ℝ) + 1 / 2) / tl i := by
      calc (t (i - 1) + 1 / 2) / t i ≤ ((th (i - 1) : ℝ) + 1 / 2) / t i :=
            div_le_div_of_nonneg_right (by linarith) p0.le
        _ ≤ ((th (i - 1) : ℝ) + 1 / 2) / tl i :=
            div_le_div_of_nonneg_left (by linarith) htl a2
    linarith
  · push_cast; exact offset_nonneg hadm htb hi1 hik

lemma xL_le {i : ℕ} (hi1 : 1 ≤ i) : (xL k tl th i : ℝ) ≤ spineX k t i := by
  unfold xL spineX
  push_cast
  rw [lsum_cast, sum_Icc_eq_range]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro r hr
  simp only [Finset.mem_range] at hr
  exact dL_le_offset hadm htb (by omega) (by omega)

lemma le_xU {i : ℕ} (hi1 : 1 ≤ i) : spineX k t i ≤ (xU k tl th i : ℝ) := by
  unfold xU spineX
  push_cast
  rw [lsum_cast, sum_Icc_eq_range]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro r hr
  simp only [Finset.mem_range] at hr
  exact offset_le_dU hadm htb (by omega) (by omega)

end bounds

/-! ## The cut recursion -/

/-- One backward step of the cut recursion at shield `i`, from a bound `T ≥ τ (i+1)`. -/
def cutStep (N k : ℕ) (tl th : ℕ → ℚ) (i : ℕ) (T : ℚ) : ℚ :=
  let wL := max 0 (tl (i + 1) - th i - 1)
  let wU := th (i + 1) - tl i - 1
  let X := xU k tl th (i + 1)
  let M := rdU (T + max (wL * X) (wU * X))
  let uL := max 0 ((N : ℚ) - th i - 2 * ((k : ℚ) - i))
  let uU := (N : ℚ) - tl i - 2 * ((k : ℚ) - i)
  rdU (min (M - xL k tl th (i + 1) + 1 / 2)
    (max (uL * (M + 1 / 2) / (1 + uL)) (uU * (M + 1 / 2) / (1 + uU))))

/-- `n` backward steps starting at shield `i`. -/
def cutAux (N k : ℕ) (tl th : ℕ → ℚ) : ℕ → ℕ → ℚ → ℚ
  | 0, _, T => T
  | n + 1, i, T => cutAux N k tl th n (i - 1) (cutStep N k tl th i T)

/-- The cut test for a tower on shield `j`: cut at `c = j + 1`. -/
def cutOK (N k : ℕ) (tl th : ℕ → ℚ) (j : ℕ) : Bool :=
  let c := j + 1
  let T := cutAux N k tl th (k - c) (k - 1) 0
  let uL := max 0 ((N : ℚ) - th c - 2 * ((k : ℚ) - c))
  let uU := (N : ℚ) - tl c - 2 * ((k : ℚ) - c)
  let a := xL k tl th c - 1
  decide (c + 1 ≤ k) && decide (T < min (uL * a) (uU * a))

/-- The global moment test for a tower on shield `j`. -/
def momentOK (N k : ℕ) (tl th : ℕ → ℚ) (j : ℕ) : Bool :=
  decide (0 < 2 * lsum (fun r => xL k tl th (r + 1)) k
    + ((N : ℚ) - 2 * k) * (xL k tl th (j + 1) - 1))

/-- Tension test: `t j > 2 j` contradicts the force on shield `j`. -/
def tensionOK (tl : ℕ → ℚ) (j : ℕ) : Bool := decide (2 * (j : ℚ) < tl j)

/-- All shields `1 ≤ j ≤ min (k-1) jmax` are excluded. -/
def towersOK (N k jmax : ℕ) (tl th : ℕ → ℚ) : Bool :=
  (List.range (min (k - 1) jmax)).all fun j' =>
    tensionOK tl (j' + 1) || momentOK N k tl th (j' + 1) || cutOK N k tl th (j' + 1)

/-- Some increment is below one. -/
def loadEx (k : ℕ) (tl th : ℕ → ℚ) : Bool :=
  (List.range k).any fun r => decide (th (r + 1) - tl r < 1)

/-- The score bound is below the competitor's score. -/
def scoreEx (k : ℕ) (tl th : ℕ → ℚ) (cs : ℚ) : Bool :=
  decide (lsum (fun r => dU tl th (r + 1)) k < cs)

/-- The lower end of the bracket for the hint `m`. -/
def brLo (m : ℚ) : ℚ := max 1 (m - 2 / 10 ^ 12)

/-- The upper end of the bracket for the hint `m`. -/
def brHi (m : ℚ) : ℚ := max 1 (min 2 (m + 2 / 10 ^ 12))

/-- One height `k` excluded with hint `m`. -/
def caseOK (N jmax k : ℕ) (cs m : ℚ) : Bool :=
  let A := brLo m
  let B := brHi m
  let lo := orbit stepD (k - 1) (A, 2 * A)
  let hi := orbit stepU (k - 1) (B, 2 * B)
  let tl := tLo N k lo
  let th := tHi N k hi
  (decide (A = 1) || decide (((orbit stepU (k - 1) (A, 2 * A)).getD (k - 1) (0, 0)).1 < N)) &&
  (decide (B = 2) || decide ((N : ℚ) < ((orbit stepD (k - 1) (B, 2 * B)).getD (k - 1) (0, 0)).1)) &&
  (decide ((N : ℚ) < (lo.getD (k - 1) (0, 0)).1) ||
    decide ((hi.getD (k - 1) (0, 0)).1 < N) ||
    loadEx k tl th || scoreEx k tl th cs || towersOK N k jmax tl th)

/-- All heights from `k` on, one hint each. -/
def casesOK (N jmax : ℕ) (cs : ℚ) : ℕ → List ℚ → Bool
  | _, [] => true
  | k, m :: ms => caseOK N jmax k cs m && casesOK N jmax cs (k + 1) ms

/-- The competitor is an admissible sequence of height `comp.length - 1`. -/
def compOK (N : ℕ) (comp : List ℚ) : Bool :=
  decide (2 ≤ comp.length) && decide (comp.getD 0 0 = 0) &&
  decide (comp.getD (comp.length - 1) 0 = N) &&
  (List.range (comp.length - 1)).all fun r => decide (comp.getD r 0 + 1 ≤ comp.getD (r + 1) 0)

/-- The exact score of the competitor. -/
def compScore (comp : List ℚ) : ℚ :=
  lsum (fun r => 1 - (comp.getD r 0 + 1 / 2) / comp.getD (r + 1) 0) (comp.length - 1)

/-- The certificate for one `N`. -/
def checkN (N jmax : ℕ) (comp : List ℚ) (ms : List ℚ) : Bool :=
  compOK N comp &&
  decide (2 * N < ((ms.length + 2) / 2) * ((ms.length + 2) / 2 + 1)) &&
  casesOK N jmax (compScore comp) 2 ms

/-! ## Soundness -/

lemma compOK_sound {N : ℕ} {comp : List ℚ} (h : compOK N comp = true) :
    Admissible N (comp.length - 1) (fun n => ((comp.getD n 0 : ℚ) : ℝ)) ∧
      score (comp.length - 1) (fun n => ((comp.getD n 0 : ℚ) : ℝ)) =
        ((compScore comp : ℚ) : ℝ) := by
  simp only [compOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · show ((comp.getD 0 0 : ℚ) : ℝ) = 0
    rw [h2]; simp
  · show ((comp.getD (comp.length - 1) 0 : ℚ) : ℝ) = N
    rw [h3]; simp
  · intro r hr1 hrk
    have := h4 (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at this
    show ((comp.getD (r - 1) 0 : ℚ) : ℝ) + 1 ≤ ((comp.getD r 0 : ℚ) : ℝ)
    exact_mod_cast this
  · rw [score_eq_range, compScore, lsum_cast]
    apply Finset.sum_congr rfl
    intro r _
    simp [offset]

lemma casesOK_get {N jmax : ℕ} {cs : ℚ} :
    ∀ (ms : List ℚ) (k0 : ℕ), casesOK N jmax cs k0 ms = true →
      ∀ k, k0 ≤ k → k < k0 + ms.length → caseOK N jmax k cs (ms.getD (k - k0) 0) = true := by
  intro ms
  induction ms with
  | nil => intro k0 _ k h1 h2; simp at h2; omega
  | cons m ms ih =>
    intro k0 h k h1 h2
    simp only [casesOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · simpa using h.1
    · have := ih (k0 + 1) h.2 k (by omega) (by simp at h2; omega)
      rw [show k - k0 = (k - (k0 + 1)) + 1 by omega, List.getD_cons_succ]
      exact this

/-- The hypotheses of the main theorem, bundled. -/
structure Scenario (N k j : ℕ) (t : ℕ → ℝ) (y : ℕ → ℝ) (c p : ℝ) (u τ : ℕ → ℝ) : Prop where
  opt : Optimal N k t
  hN : 3 ≤ N
  hV : 2 * k < N
  hj1 : 1 ≤ j
  hjk : j < k
  tow : SingleTowerConditions N k t j y c p u τ

section scen
variable {N k j : ℕ} {t : ℕ → ℝ} {y : ℕ → ℝ} {c p : ℝ} {u τ : ℕ → ℝ}
  (S : Scenario N k j t y c p u τ)
include S

lemma Scenario.adm : Admissible N k t := S.opt.1
lemma Scenario.t0 : t 0 = 0 := S.opt.1.2.1
lemma Scenario.tk : t k = N := S.opt.1.2.2.1
lemma Scenario.hst : ∀ i, 1 ≤ i → i < k → t (i + 1) * (t (i - 1) + 1 / 2) = t i ^ 2 :=
  S.opt.stationary S.hN
lemma Scenario.hnn : ∀ i, i ≤ k → 0 ≤ t i := fun _ hi => S.adm.nonneg hi

lemma Scenario.t1_ge : (1 : ℝ) ≤ t 1 := by
  have := S.adm.incr (i := 1) le_rfl (by have := S.hjk; omega)
  simp [S.t0] at this; linarith

lemma Scenario.t1_le : t 1 ≤ 2 := by
  have := tension S.tow S.hj1 S.hjk S.tk 1 le_rfl S.hj1
  push_cast at this; linarith

lemma Scenario.lo_bound {A : ℚ} (hA0 : 0 ≤ A) (hA : (A : ℝ) ≤ t 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k) :
    (((orbit stepD (k - 1) (A, 2 * A)).getD (i - 1) (0, 0)).1 : ℝ) ≤ t i := by
  rw [orbit_getD _ _ _ _ _ (by omega)]
  have := (box_lo S.hst S.hnn S.t0 hA0 hA (i - 1) (by omega)).1
  rwa [show i - 1 + 1 = i by omega] at this

lemma Scenario.hi_bound {B : ℚ} (hB : t 1 ≤ (B : ℝ)) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    t i ≤ (((orbit stepU (k - 1) (B, 2 * B)).getD (i - 1) (0, 0)).1 : ℝ) := by
  rw [orbit_getD _ _ _ _ _ (by omega)]
  have := (box_hi S.hst S.hnn S.t0 hB (i - 1) (by omega)).1
  rwa [show i - 1 + 1 = i by omega] at this

lemma Scenario.tbounds {A B : ℚ} (hA0 : 0 ≤ A) (hA : (A : ℝ) ≤ t 1) (hB : t 1 ≤ (B : ℝ)) :
    ∀ i, i ≤ k → ((tLo N k (orbit stepD (k - 1) (A, 2 * A)) i : ℚ) : ℝ) ≤ t i ∧
      t i ≤ ((tHi N k (orbit stepU (k - 1) (B, 2 * B)) i : ℚ) : ℝ) := by
  intro i hik
  unfold tLo tHi
  by_cases h0 : i = 0
  · subst h0; simp [S.t0]
  by_cases hk : i = k
  · rw [if_neg h0, if_pos hk, if_neg h0, if_pos hk, hk, S.tk]; simp
  rw [if_neg h0, if_neg hk, if_neg h0, if_neg hk]
  exact ⟨S.lo_bound hA0 hA (by omega) hik, S.hi_bound hB (by omega) hik⟩

/-- The forces below the tower. -/
lemma Scenario.u_below {i : ℕ} (hji : j < i) (hik : i ≤ k) :
    u i = N - t i - 2 * ((k : ℝ) - i) := by
  have := forces_eq S.tow S.hjk S.tk i (by have := S.hj1; omega) hik
  rw [if_neg (by omega)] at this
  linarith

lemma Scenario.towers_sound {jmax : ℕ} {tl th : ℕ → ℚ}
    (htb : ∀ i, i ≤ k → (tl i : ℝ) ≤ t i ∧ t i ≤ (th i : ℝ)) (hj : j ≤ jmax)
    (h : towersOK N k jmax tl th = true) : False := by
  have hadm := S.adm
  simp only [towersOK, List.all_eq_true, List.mem_range] at h
  have hj' := h (j - 1) (by have := S.hj1; have := S.hjk; omega)
  rw [show j - 1 + 1 = j by have := S.hj1; omega] at hj'
  simp only [Bool.or_eq_true] at hj'
  rcases hj' with (hT | hM) | hC
  · -- tension
    simp only [tensionOK, decide_eq_true_eq] at hT
    have h1 := tension S.tow S.hj1 S.hjk S.tk j S.hj1 le_rfl
    have h2 := (htb j S.hjk.le).1
    have : (2 * (j : ℝ)) < (tl j : ℝ) := by exact_mod_cast hT
    linarith
  · -- global moment
    simp only [momentOK, decide_eq_true_eq] at hM
    have hmb := moment_bound S.tow S.hj1 S.hjk S.hV
    have hVpos : (0 : ℝ) < (N : ℝ) - 2 * k := by
      have : ((2 * k : ℕ) : ℝ) < N := by exact_mod_cast S.hV
      push_cast at this; linarith
    have hx : ∀ i, 1 ≤ i → (xL k tl th i : ℝ) ≤ spineX k t i := fun i hi => xL_le hadm htb hi
    have hsum : ∑ i ∈ Icc 1 k, ((xL k tl th i : ℚ) : ℝ) ≤ ∑ i ∈ Icc 1 k, spineX k t i := by
      apply Finset.sum_le_sum; intro i hi; simp only [Finset.mem_Icc] at hi; exact hx i hi.1
    have hcast : ((lsum (fun r => xL k tl th (r + 1)) k : ℚ) : ℝ) =
        ∑ i ∈ Icc 1 k, ((xL k tl th i : ℚ) : ℝ) := by
      rw [lsum_cast, sum_Icc_one]
    have hM' : (0 : ℝ) < 2 * ((lsum (fun r => xL k tl th (r + 1)) k : ℚ) : ℝ)
        + ((N : ℝ) - 2 * k) * (((xL k tl th (j + 1) : ℚ) : ℝ) - 1) := by
      exact_mod_cast hM
    have hxj := hx (j + 1) (by omega)
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hxj 1) hVpos.le
    rw [hcast] at hM'
    linarith
  · -- cut
    simp only [cutOK, Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨hck, hlt⟩ := hC
    set c0 := j + 1 with hc0
    -- the backward recursion
    have hrec : ∀ n i (T : ℚ), i + 1 ≤ k → c0 + n ≤ i + 1 → τ (i + 1) ≤ (T : ℝ) →
        τ (i + 1 - n) ≤ (cutAux N k tl th n i T : ℝ) := by
      intro n
      induction n with
      | zero => intro i T _ _ hT; simpa [cutAux] using hT
      | succ n ih =>
        intro i T hik hci hT
        simp only [cutAux]
        have hstep : τ i ≤ (cutStep N k tl th i T : ℝ) := by
          have hi2 : 2 ≤ i := by have := S.hj1; omega
          have hik' : i < k := by omega
          have hij : i ≠ j := by omega
          have b0 := htb i hik'.le
          have b1 := htb (i + 1) hik
          have hxu := le_xU hadm htb (i := i + 1) (by omega)
          have hxl := xL_le hadm htb (i := i + 1) (by omega)
          have hω0 : 0 ≤ extLoad t (i + 1) := by
            unfold extLoad; simp only [Nat.add_sub_cancel]
            have := hadm.incr (i := i + 1) (by omega) hik
            simp only [Nat.add_sub_cancel] at this; linarith
          have hωL : ((max 0 (tl (i + 1) - th i - 1) : ℚ) : ℝ) ≤ extLoad t (i + 1) := by
            push_cast; apply max_le hω0; unfold extLoad
            simp only [Nat.add_sub_cancel]; linarith [b0.2, b1.1]
          have hωU : extLoad t (i + 1) ≤ ((th (i + 1) - tl i - 1 : ℚ) : ℝ) := by
            push_cast; unfold extLoad; simp only [Nat.add_sub_cancel]; linarith [b0.1, b1.2]
          set X : ℚ := xU k tl th (i + 1)
          set wL : ℚ := max 0 (tl (i + 1) - th i - 1)
          set wU : ℚ := th (i + 1) - tl i - 1
          have hωx : extLoad t (i + 1) * spineX k t (i + 1) ≤
              ((max (wL * X) (wU * X) : ℚ) : ℝ) := by
            calc extLoad t (i + 1) * spineX k t (i + 1) ≤ extLoad t (i + 1) * (X : ℝ) :=
                  mul_le_mul_of_nonneg_left hxu hω0
              _ ≤ max ((wL : ℝ) * X) ((wU : ℝ) * X) := by
                  rcases le_total 0 (X : ℝ) with hX | hX
                  · apply le_max_of_le_right
                    exact mul_le_mul_of_nonneg_right hωU hX
                  · apply le_max_of_le_left
                    exact mul_le_mul_of_nonpos_right hωL hX
              _ = ((max (wL * X) (wU * X) : ℚ) : ℝ) := by push_cast; rfl
          set M : ℚ := rdU (T + max (wL * X) (wU * X))
          have hM : τ (i + 1) + extLoad t (i + 1) * spineX k t (i + 1) ≤ (M : ℝ) := by
            apply le_rdU_real; push_cast at hωx ⊢; linarith
          obtain ⟨s1, s2⟩ := cut_step S.tow hi2 hik' hij hM
          have hu := S.u_below (i := i) (by omega) hik'.le
          have huL : ((max 0 ((N : ℚ) - th i - 2 * ((k : ℚ) - i)) : ℚ) : ℝ) ≤ u i := by
            push_cast; apply max_le (S.tow.2.2.2.2.1 i (by omega) hik'); rw [hu]; linarith [b0.2]
          have huU : u i ≤ (((N : ℚ) - tl i - 2 * ((k : ℚ) - i) : ℚ) : ℝ) := by
            push_cast; rw [hu]; linarith [b0.1]
          have huL0 : (0 : ℝ) ≤ ((max 0 ((N : ℚ) - th i - 2 * ((k : ℚ) - i)) : ℚ) : ℝ) := by
            push_cast; exact le_max_left _ _
          have henv := env_le_max (M := (M : ℝ)) huL0 huL huU
          show τ i ≤ ((rdU (min (M - xL k tl th (i + 1) + 1 / 2)
            (max ((max 0 ((N : ℚ) - th i - 2 * ((k : ℚ) - i))) * (M + 1 / 2) / (1 + (max 0 ((N : ℚ) - th i - 2 * ((k : ℚ) - i)))))
              (((N : ℚ) - tl i - 2 * ((k : ℚ) - i)) * (M + 1 / 2) / (1 + ((N : ℚ) - tl i - 2 * ((k : ℚ) - i)))))) : ℚ) : ℝ)
          apply le_rdU_real
          push_cast
          apply le_min
          · linarith
          · push_cast at henv; exact le_trans s2 henv
        have := ih (i - 1) (cutStep N k tl th i T) (by omega) (by omega)
          (by rw [show i - 1 + 1 = i by omega]; exact hstep)
        rwa [show i - 1 + 1 - n = i + 1 - (n + 1) by omega] at this
    have hk1 : 1 ≤ k := by omega
    have hτk : τ (k - 1 + 1) ≤ ((0 : ℚ) : ℝ) := by
      rw [show k - 1 + 1 = k by omega, S.tow.2.2.2.2.2.2.1]; simp
    have hT := hrec (k - c0) (k - 1) 0 (by omega) (by omega) hτk
    rw [show k - 1 + 1 - (k - c0) = c0 by omega] at hT
    have hstart := cut_start S.tow (c0 := c0) (by have := S.hj1; omega) (by omega)
    have hu := S.u_below (i := c0) (by omega) (by omega)
    have bc := htb c0 (by omega)
    have hxl := xL_le hadm htb (i := c0) (by omega)
    set a : ℚ := xL k tl th c0 - 1 with ha
    have huL : ((max 0 ((N : ℚ) - th c0 - 2 * ((k : ℚ) - c0)) : ℚ) : ℝ) ≤ u c0 := by
      push_cast; apply max_le (S.tow.2.2.2.2.1 c0 (by omega) (by omega)); rw [hu]
      linarith [bc.2]
    have huU : u c0 ≤ (((N : ℚ) - tl c0 - 2 * ((k : ℚ) - c0) : ℚ) : ℝ) := by
      push_cast; rw [hu]; linarith [bc.1]
    have hu0 : 0 ≤ u c0 := S.tow.2.2.2.2.1 c0 (by omega) (by omega)
    have h1 : u c0 * (a : ℝ) ≤ u c0 * (spineX k t c0 - 1) := by
      apply mul_le_mul_of_nonneg_left _ hu0; rw [ha]; push_cast; linarith
    have h2 : ((min (max 0 ((N : ℚ) - th c0 - 2 * ((k : ℚ) - c0)) * a)
        (((N : ℚ) - tl c0 - 2 * ((k : ℚ) - c0)) * a) : ℚ) : ℝ) ≤ u c0 * (a : ℝ) := by
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_mul]
      rcases le_total 0 (a : ℝ) with ha | ha
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_right huL ha)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_right huU ha)
    have h3 : ((cutAux N k tl th (k - c0) (k - 1) 0 : ℚ) : ℝ) <
        ((min (max 0 ((N : ℚ) - th c0 - 2 * ((k : ℚ) - c0)) * a)
          (((N : ℚ) - tl c0 - 2 * ((k : ℚ) - c0)) * a) : ℚ) : ℝ) := by
      exact_mod_cast hlt
    linarith

theorem Scenario.caseOK_sound {jmax : ℕ} {cs m : ℚ} (hj : j ≤ jmax)
    (hcs : (cs : ℝ) ≤ score k t) (h : caseOK N jmax k cs m = true) : False := by
  have hadm := S.adm
  have hk1 : 1 ≤ k := by have := S.hjk; omega
  simp only [caseOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbA, hbB⟩, hex⟩ := h
  set A := brLo m
  set B := brHi m
  have hA1 : (1 : ℚ) ≤ A := le_max_left _ _
  have hB1 : (1 : ℚ) ≤ B := le_max_left _ _
  -- the bracket
  have hA : (A : ℝ) ≤ t 1 := by
    rcases hbA with h1 | h1
    · rw [h1]; push_cast; exact S.t1_ge
    · by_contra hc
      push Not at hc
      have := S.hi_bound (B := A) hc.le (i := k) hk1 le_rfl
      have h1' : (((orbit stepU (k - 1) (A, 2 * A)).getD (k - 1) (0, 0)).1 : ℝ) < N := by
        exact_mod_cast h1
      rw [S.tk] at this; linarith
  have hB : t 1 ≤ (B : ℝ) := by
    rcases hbB with h1 | h1
    · rw [h1]; push_cast; exact S.t1_le
    · by_contra hc
      have hB0 : (0 : ℚ) ≤ B := by linarith
      push Not at hc
      have := S.lo_bound (A := B) hB0 hc.le (i := k) hk1 le_rfl
      have h1' : (N : ℝ) < (((orbit stepD (k - 1) (B, 2 * B)).getD (k - 1) (0, 0)).1 : ℝ) := by
        exact_mod_cast h1
      rw [S.tk] at this; linarith
  have htb := S.tbounds (by linarith) hA hB
  set tl := tLo N k (orbit stepD (k - 1) (A, 2 * A))
  set th := tHi N k (orbit stepU (k - 1) (B, 2 * B))
  rcases hex with (((hr1 | hr2) | hld) | hsc) | htw
  · have := S.lo_bound (by linarith) hA (i := k) hk1 le_rfl
    have h' : (N : ℝ) < (((orbit stepD (k - 1) (A, 2 * A)).getD (k - 1) (0, 0)).1 : ℝ) := by
      exact_mod_cast hr1
    rw [S.tk] at this; linarith
  · have := S.hi_bound hB (i := k) hk1 le_rfl
    have h' : (((orbit stepU (k - 1) (B, 2 * B)).getD (k - 1) (0, 0)).1 : ℝ) < N := by
      exact_mod_cast hr2
    rw [S.tk] at this; linarith
  · simp only [loadEx, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hld
    obtain ⟨r, hr, hlt⟩ := hld
    have b0 := (htb r (by omega)).1
    have b1 := (htb (r + 1) hr).2
    have := hadm.incr (i := r + 1) (by omega) hr
    simp only [Nat.add_sub_cancel] at this
    have : ((th (r + 1) - tl r : ℚ) : ℝ) < 1 := by exact_mod_cast hlt
    push_cast at this
    linarith
  · simp only [scoreEx, decide_eq_true_eq] at hsc
    have hle : score k t ≤ ((lsum (fun r => dU tl th (r + 1)) k : ℚ) : ℝ) := by
      rw [score_eq_range, lsum_cast]
      apply Finset.sum_le_sum
      intro r hr
      simp only [Finset.mem_range] at hr
      exact offset_le_dU hadm htb (by omega) (by omega)
    have : ((lsum (fun r => dU tl th (r + 1)) k : ℚ) : ℝ) < cs := by exact_mod_cast hsc
    linarith
  · exact S.towers_sound htb hj htw

end scen

/-- Complete-pair bound: `t (2m) ≥ m (m+1) / 2` at an optimum. -/
lemma Optimal.pair_bound {N k : ℕ} {t : ℕ → ℝ} (ht : Optimal N k t) :
    ∀ m, 2 * m ≤ k → (m : ℝ) * (m + 1) / 2 ≤ t (2 * m) := by
  intro m
  induction m with
  | zero => intro _; simp [ht.1.2.1]
  | succ m ih =>
    intro hm
    have h0 := ih (by omega)
    have hadm := ht.1
    have hdel : t (2 * m + 1) ≤
        (2 * (t (2 * m + 1) - t (2 * m)) - 1) * (t (2 * m + 2) - t (2 * m + 1)) := by
      have := ht.deletion (i := 2 * m + 1) (by omega) (by omega)
      simpa using this
    have i1 : t (2 * m) + 1 ≤ t (2 * m + 1) := by
      have := hadm.incr (i := 2 * m + 1) (by omega) (by omega); simpa using this
    have i2 : t (2 * m + 1) + 1 ≤ t (2 * m + 2) := by
      have := hadm.incr (i := 2 * m + 2) (by omega) (by omega); simpa using this
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    push_cast
    set a := t (2 * m)
    set b := t (2 * m + 1)
    set c := t (2 * m + 2)
    set X := 2 * (b - a) - 1 with hX
    set Y := 2 * (c - b) with hY
    have hX1 : 1 ≤ X := by rw [hX]; linarith
    have hY2 : 2 ≤ Y := by rw [hY]; linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hXY : (m : ℝ) * m + m + 2 ≤ X * Y := by
      have : X * Y = 2 * ((2 * (b - a) - 1) * (c - b)) := by rw [hX, hY]; ring
      rw [this]; nlinarith
    by_contra hc
    push Not at hc
    have hs : X + Y < 2 * m + 1 := by rw [hX, hY]; nlinarith
    nlinarith [sq_nonneg (X - Y)]

/-- Soundness of the per-`N` certificate. -/
theorem checkN_sound {N jmax : ℕ} {comp ms : List ℚ} (hN : 3 ≤ N)
    (h : checkN N jmax comp ms = true) :
    NoSingleTower N (fun j => j ≤ jmax) := by
  intro k t hopt hV j hj1 hjk hjm ⟨y, c, p, u, τ, htow⟩
  have S : Scenario N k j t y c p u τ := ⟨hopt, hN, hV, hj1, hjk, htow⟩
  simp only [checkN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcomp, htail⟩, hcases⟩ := h
  obtain ⟨cadm, cscore⟩ := compOK_sound hcomp
  have hcs : ((compScore comp : ℚ) : ℝ) ≤ score k t := by
    rw [← cscore]; exact hopt.2 _ _ cadm
  by_cases hkK : k < 2 + ms.length
  · have := casesOK_get ms 2 hcases k (by omega) hkK
    exact S.caseOK_sound hjm hcs this
  · -- the complete-pair bound passes `N` at `2 ⌊K/2⌋ ≤ k`
    set m0 := (ms.length + 2) / 2
    have hpb := hopt.pair_bound m0 (by omega)
    have hmono := S.adm.mono (i := 2 * m0) (m := k) (by omega) le_rfl
    rw [S.tk] at hmono
    have : ((2 * N : ℕ) : ℝ) < ((m0 * (m0 + 1) : ℕ) : ℝ) := by exact_mod_cast htail
    push_cast at this
    linarith

end BlockTower
