module

public import Mathlib

@[expose] public section

/-!
# Fixed-point complex ball arithmetic for kernel evaluation

A ball is a pair `(c, e)` of a Gaussian integer `c` and a radius `e : ℕ`.  At scale `D` it
represents every `z : ℂ` with `‖D z - c‖ ≤ e`.  All operations are computable on integers, so
`decide +kernel` can run them; each comes with a soundness lemma.
-/

namespace MertensDisproof

open Complex

/-- Gaussian integers as pairs. -/
abbrev GI := ℤ × ℤ

/-- A ball: centre and radius. -/
abbrev Ball := GI × ℕ

/-- The complex number of a Gaussian integer. -/
noncomputable def gz (c : GI) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * I

/-- The 1-norm, an upper bound for the modulus. -/
def n1 (c : GI) : ℕ := c.1.natAbs + c.2.natAbs

def gadd (a b : GI) : GI := (a.1 + b.1, a.2 + b.2)

def gneg (a : GI) : GI := (-a.1, -a.2)

def gmul (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def gdiv (a : GI) (K : ℕ) : GI := (a.1 / (K : ℤ), a.2 / (K : ℤ))

theorem gz_gadd (a b : GI) : gz (gadd a b) = gz a + gz b := by
  simp only [gz, gadd]; push_cast; ring

theorem gz_gneg (a : GI) : gz (gneg a) = -gz a := by
  simp only [gz, gneg]; push_cast; ring

theorem gz_gmul (a b : GI) : gz (gmul a b) = gz a * gz b := by
  simp only [gz, gmul]; push_cast
  linear_combination (-(a.2 : ℂ) * b.2) * Complex.I_mul_I

theorem norm_gz_le (c : GI) : ‖gz c‖ ≤ (n1 c : ℝ) := by
  unfold gz n1
  calc ‖(c.1 : ℂ) + (c.2 : ℂ) * I‖ ≤ ‖(c.1 : ℂ)‖ + ‖(c.2 : ℂ) * I‖ := norm_add_le _ _
    _ = |(c.1 : ℝ)| + |(c.2 : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    _ = ((c.1.natAbs + c.2.natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

theorem real_div_le_nat_div_succ (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have h' : (a : ℝ) < b * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast h
  rw [div_le_iff₀ hbr]
  linarith

theorem gdiv_err (a : GI) {K : ℕ} (hK : 0 < K) : ‖gz a / (K : ℂ) - gz (gdiv a K)‖ ≤ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have key : ∀ x : ℤ, |(x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ)| ≤ 1 := by
    intro x
    have h1 := Int.emod_add_mul_ediv x K
    have h2 := Int.emod_nonneg x (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos x (by exact_mod_cast hK : (0 : ℤ) < K)
    have h1' : (x : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) + K * ((x / (K : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    have h2' : (0 : ℝ) ≤ ((x % (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
    have h3' : ((x % (K : ℤ) : ℤ) : ℝ) < K := by exact_mod_cast h3
    have e : (x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) / K := by
      field_simp; linarith
    rw [e, abs_of_nonneg (div_nonneg h2' hKr.le)]
    exact (div_le_one hKr).mpr h3'.le
  have e : gz a / (K : ℂ) - gz (gdiv a K) =
      (((a.1 : ℝ) / K - ((a.1 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) +
        (((a.2 : ℝ) / K - ((a.2 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I := by
    simp only [gz, gdiv]; push_cast; ring
  rw [e]
  calc _ ≤ ‖(((a.1 : ℝ) / K - ((a.1 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)‖ +
        ‖(((a.2 : ℝ) / K - ((a.2 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact add_le_add (key _) (key _)
    _ = 2 := by norm_num

/-- `W` lies within `e` of the Gaussian integer `c`. -/
def Ap (c : GI) (e : ℕ) (W : ℂ) : Prop := ‖W - gz c‖ ≤ (e : ℝ)

theorem Ap.weaken {c : GI} {e e' : ℕ} {W : ℂ} (h : Ap c e W) (he : e ≤ e') : Ap c e' W :=
  le_trans h (by exact_mod_cast he)

theorem Ap.add {c1 c2 : GI} {e1 e2 : ℕ} {W1 W2 : ℂ} (h1 : Ap c1 e1 W1) (h2 : Ap c2 e2 W2) :
    Ap (gadd c1 c2) (e1 + e2) (W1 + W2) := by
  unfold Ap at *
  rw [gz_gadd, Nat.cast_add]
  have e : W1 + W2 - (gz c1 + gz c2) = (W1 - gz c1) + (W2 - gz c2) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem Ap.neg {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : Ap (gneg c) e (-W) := by
  unfold Ap at *
  rw [gz_gneg, ← neg_sub', norm_neg]
  exact h

theorem Ap.mul {c1 c2 : GI} {e1 e2 : ℕ} {W1 W2 : ℂ} (h1 : Ap c1 e1 W1) (h2 : Ap c2 e2 W2) :
    Ap (gmul c1 c2) (n1 c1 * e2 + n1 c2 * e1 + e1 * e2) (W1 * W2) := by
  unfold Ap at *
  rw [gz_gmul]
  have e : W1 * W2 - gz c1 * gz c2 =
      gz c1 * (W2 - gz c2) + gz c2 * (W1 - gz c1) + (W1 - gz c1) * (W2 - gz c2) := by ring
  rw [e]
  have k1 := mul_le_mul (norm_gz_le c1) h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have k2 := mul_le_mul (norm_gz_le c2) h1 (norm_nonneg _) (Nat.cast_nonneg _)
  have k3 := mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ ‖gz c1 * (W2 - gz c2)‖ + ‖gz c2 * (W1 - gz c1)‖ + ‖(W1 - gz c1) * (W2 - gz c2)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_mul]; push_cast; linarith

theorem Ap.div {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) {K : ℕ} (hK : 0 < K) :
    Ap (gdiv c K) (e / K + 3) (W / (K : ℂ)) := by
  unfold Ap at *
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have e1 : W / (K : ℂ) - gz (gdiv c K) =
      (W - gz c) / (K : ℂ) + (gz c / (K : ℂ) - gz (gdiv c K)) := by ring
  have k1 : ‖(W - gz c) / (K : ℂ)‖ ≤ (e : ℝ) / K := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right h hKr.le
  have k2 := real_div_le_nat_div_succ e hK
  rw [e1]
  calc _ ≤ ‖(W - gz c) / (K : ℂ)‖ + ‖gz c / (K : ℂ) - gz (gdiv c K)‖ := norm_add_le _ _
    _ ≤ (e : ℝ) / K + 2 := add_le_add k1 (gdiv_err c hK)
    _ ≤ _ := by push_cast; linarith

theorem Ap.norm_le {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : ‖W‖ ≤ ((n1 c + e : ℕ) : ℝ) := by
  unfold Ap at h
  have e1 : W = (W - gz c) + gz c := by ring
  rw [e1, Nat.cast_add]
  exact (norm_add_le _ _).trans (by linarith [norm_gz_le c])

/-- `b` represents `z` at scale `D`. -/
def Rp (D : ℕ) (b : Ball) (z : ℂ) : Prop := Ap b.1 b.2 ((D : ℂ) * z)

def bzero : Ball := ((0, 0), 0)

def bone (D : ℕ) : Ball := (((D : ℤ), 0), 0)

def badd (x y : Ball) : Ball := (gadd x.1 y.1, x.2 + y.2)

def bneg (x : Ball) : Ball := (gneg x.1, x.2)

def bmul (D : ℕ) (x y : Ball) : Ball :=
  (gdiv (gmul x.1 y.1) D, (n1 x.1 * y.2 + n1 y.1 * x.2 + x.2 * y.2) / D + 3)

def bdivN (x : Ball) (K : ℕ) : Ball := (gdiv x.1 K, x.2 / K + 3)

theorem rp_zero (D : ℕ) : Rp D bzero 0 := by
  simp [Rp, Ap, bzero, gz]

theorem rp_one (D : ℕ) : Rp D (bone D) 1 := by
  simp [Rp, Ap, bone, gz]

theorem Rp.weaken {D : ℕ} {x : Ball} {z : ℂ} (h : Rp D x z) {e : ℕ} (he : x.2 ≤ e) :
    Rp D (x.1, e) z := Ap.weaken h he

theorem Rp.add {D : ℕ} {x y : Ball} {z w : ℂ} (hx : Rp D x z) (hy : Rp D y w) :
    Rp D (badd x y) (z + w) := by
  unfold Rp at *
  rw [mul_add]
  exact Ap.add hx hy

theorem Rp.neg {D : ℕ} {x : Ball} {z : ℂ} (hx : Rp D x z) : Rp D (bneg x) (-z) := by
  unfold Rp at *
  rw [mul_neg]
  exact Ap.neg hx

theorem Rp.mul {D : ℕ} (hD : 0 < D) {x y : Ball} {z w : ℂ} (hx : Rp D x z) (hy : Rp D y w) :
    Rp D (bmul D x y) (z * w) := by
  unfold Rp at *
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have e : (D : ℂ) * (z * w) = (D * z) * (D * w) / (D : ℂ) := by field_simp
  rw [e]
  exact (Ap.mul hx hy).div hD

theorem Rp.divN {D : ℕ} {x : Ball} {z : ℂ} (hx : Rp D x z) {K : ℕ} (hK : 0 < K) :
    Rp D (bdivN x K) (z / (K : ℂ)) := by
  unfold Rp at *
  rw [← mul_div_assoc]
  exact Ap.div hx hK

theorem Rp.norm_le {D : ℕ} (hD : 0 < D) {x : Ball} {z : ℂ} (hx : Rp D x z) :
    ‖z‖ ≤ ((n1 x.1 + x.2 : ℕ) : ℝ) / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h := Ap.norm_le hx
  rw [norm_mul, Complex.norm_natCast] at h
  rw [le_div_iff₀ hDr]
  linarith

/-! ### The exponential function -/

/-- `∑_{i<n} x^i k! / (k+i)!`; for `k = 0` the Taylor polynomial of `exp`. -/
noncomputable def Hs (k n : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, x ^ i * (k.factorial : ℂ) / ((k + i).factorial : ℂ)

theorem Hs_succ (k n : ℕ) (x : ℂ) :
    Hs k (n + 1) x = 1 + x * Hs (k + 1) n x / ((k + 1 : ℕ) : ℂ) := by
  unfold Hs
  have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_div, add_comm]
  congr 1
  · rw [pow_zero, one_mul, add_zero, div_self hk]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : k + (i + 1) = k + 1 + i := by omega
    have h3 : (((k + 1 + i).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    rw [h2, h1, pow_succ]
    field_simp

theorem Hs_zero (n : ℕ) (x : ℂ) :
    Hs 0 n x = ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℂ) := by
  unfold Hs; simp

/-- Horner evaluation of the Taylor polynomial of `exp`. -/
def hornerExp (D : ℕ) (x : Ball) : ℕ → Ball → Ball
  | 0, h => h
  | k + 1, h => hornerExp D x k (badd (bone D) (bdivN (bmul D x h) (k + 1)))

theorem hornerExp_sound {D : ℕ} (hD : 0 < D) {x : Ball} {z : ℂ} (hx : Rp D x z) :
    ∀ (k n : ℕ) (h : Ball), Rp D h (Hs (k) n z) → Rp D (hornerExp D x k h) (Hs 0 (n + k) z) := by
  intro k
  induction k with
  | zero => intro n h hh; simpa [hornerExp] using hh
  | succ k ih =>
    intro n h hh
    have hstep : Rp D (badd (bone D) (bdivN (bmul D x h) (k + 1))) (Hs k (n + 1) z) := by
      rw [Hs_succ]
      exact (rp_one D).add ((hx.mul hD hh).divN (Nat.succ_pos k))
    have := ih (n + 1) _ hstep
    rw [show n + (k + 1) = n + 1 + k by omega]
    exact this

/-- Repeated squaring. -/
def bsq (D : ℕ) : ℕ → Ball → Ball
  | 0, b => b
  | m + 1, b => bsq D m (bmul D b b)

theorem bsq_sound {D : ℕ} (hD : 0 < D) :
    ∀ (m : ℕ) (b : Ball) (w : ℂ), Rp D b w → Rp D (bsq D m b) (w ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero => intro b w h; simpa [bsq] using h
  | succ m ih =>
    intro b w h
    have := ih _ _ (h.mul hD h)
    rw [← pow_two, ← pow_mul, ← pow_succ'] at this
    exact this

/-- `exp` of a ball: scale by `2^m`, `K` Taylor terms, `m` squarings. -/
def bexp (D K m : ℕ) (x : Ball) : Option Ball :=
  let xs := bdivN x (2 ^ m)
  let q := n1 xs.1 + xs.2
  if q ≤ D then
    let h := hornerExp D xs K bzero
    let t := q ^ K * (K + 1) / (D ^ (K - 1) * K.factorial * K) + 1
    some (bsq D m (h.1, h.2 + t))
  else none

theorem bexp_sound {D K m : ℕ} (hD : 0 < D) (hK : 0 < K) {x y : Ball} {z : ℂ} (hx : Rp D x z)
    (h : bexp D K m x = some y) : Rp D y (cexp z) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  unfold bexp at h
  simp only at h
  split_ifs at h with hq
  have hy := Option.some.inj h
  have h2m : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  set zs : ℂ := z / ((2 ^ m : ℕ) : ℂ) with hzs
  have hxs : Rp D (bdivN x (2 ^ m)) zs := hx.divN h2m
  have hnorm : ‖zs‖ ≤ ((n1 (bdivN x (2 ^ m)).1 + (bdivN x (2 ^ m)).2 : ℕ) : ℝ) / D :=
    hxs.norm_le hD
  set q : ℕ := n1 (bdivN x (2 ^ m)).1 + (bdivN x (2 ^ m)).2 with hqdef
  have hq1 : ((q : ℕ) : ℝ) / D ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hq)
  have hzs1 : ‖zs‖ ≤ 1 := hnorm.trans hq1
  have hH := hornerExp_sound hD hxs K 0 bzero (by
    have : Hs K 0 zs = 0 := by simp [Hs]
    rw [this]; exact rp_zero D)
  rw [zero_add, Hs_zero] at hH
  have hbound := Complex.exp_bound hzs1 hK
  set S : ℂ := ∑ i ∈ Finset.range K, zs ^ i / (i.factorial : ℂ) with hS
  set t : ℕ := q ^ K * (K + 1) / (D ^ (K - 1) * K.factorial * K) + 1 with ht
  have htr : (D : ℝ) * (‖zs‖ ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) ≤ (t : ℝ) := by
    have hpos : 0 < D ^ (K - 1) * K.factorial * K :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.factorial_pos K)) hK
    have h1 := real_div_le_nat_div_succ (q ^ K * (K + 1)) hpos
    have hpow : ‖zs‖ ^ K ≤ ((q : ℝ) / D) ^ K := pow_le_pow_left₀ (norm_nonneg _) hnorm K
    have hKf : (0 : ℝ) < (K.factorial : ℝ) * K := by positivity
    have hDK : (D : ℝ) ^ K = (D : ℝ) ^ (K - 1) * D := by
      rw [← pow_succ, Nat.sub_add_cancel hK]
    have e : (D : ℝ) * (((q : ℝ) / D) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) =
        ((q ^ K * (K + 1) : ℕ) : ℝ) / ((D ^ (K - 1) * K.factorial * K : ℕ) : ℝ) := by
      rw [div_pow, hDK]
      push_cast
      field_simp
    calc (D : ℝ) * (‖zs‖ ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹))
        ≤ (D : ℝ) * (((q : ℝ) / D) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ?_) hDr.le
          positivity
      _ = _ := e
      _ ≤ _ := by rw [ht]; push_cast at h1 ⊢; linarith
  have hexp : Rp D ((hornerExp D (bdivN x (2 ^ m)) K bzero).1,
      (hornerExp D (bdivN x (2 ^ m)) K bzero).2 + t) (cexp zs) := by
    unfold Rp Ap at *
    have e : (D : ℂ) * cexp zs - gz (hornerExp D (bdivN x (2 ^ m)) K bzero).1 =
        (D : ℂ) * (cexp zs - S) + ((D : ℂ) * S - gz (hornerExp D (bdivN x (2 ^ m)) K bzero).1) := by
      ring
    rw [e, Nat.cast_add]
    have k1 : ‖(D : ℂ) * (cexp zs - S)‖ ≤ (t : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hbound hDr.le).trans htr
    exact (norm_add_le _ _).trans (by linarith)
  have hsq := bsq_sound hD m _ _ hexp
  have hfin : cexp zs ^ (2 ^ m) = cexp z := by
    rw [← Complex.exp_nat_mul, hzs]
    congr 1
    have : ((2 ^ m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2m.ne'
    field_simp
  rw [hfin] at hsq
  rw [← hy]
  exact hsq

/-! ### Verified logarithms -/

theorem abs_sub_log_le {l p δ : ℝ} (hp : 1 ≤ p) (hδ : δ ≤ 1 / 2) (h : |Real.exp l - p| ≤ δ) :
    |l - Real.log p| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hp0 : 0 < p := by linarith
  have hpd : 0 < p - δ := by linarith
  rw [abs_le]
  constructor
  · have ha : Real.log (p - δ) ≤ l := by
      have := Real.log_le_log hpd (by linarith : p - δ ≤ Real.exp l)
      rwa [Real.log_exp] at this
    have hb : Real.log p - Real.log (p - δ) ≤ 2 * δ := by
      rw [← Real.log_div hp0.ne' hpd.ne']
      have hc := Real.log_le_sub_one_of_pos (div_pos hp0 hpd)
      have hd : p / (p - δ) - 1 = δ / (p - δ) := by field_simp; ring
      have he : δ / (p - δ) ≤ 2 * δ := by
        rw [div_le_iff₀ hpd]; nlinarith
      linarith
    linarith
  · have ha : l ≤ Real.log (p + δ) := by
      have := Real.log_le_log (Real.exp_pos l) (by linarith : Real.exp l ≤ p + δ)
      rwa [Real.log_exp] at this
    have hb : Real.log (p + δ) - Real.log p ≤ δ := by
      rw [← Real.log_div (by linarith) hp0.ne']
      have hc := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < p + δ) hp0)
      have hd : (p + δ) / p - 1 = δ / p := by field_simp; ring
      have he : δ / p ≤ δ := div_le_self hδ0 hp
      linarith
    linarith

/-- Error bound for a candidate mantissa `L` of `D log p`, obtained by exponentiating. -/
def logErr (D K m p : ℕ) (L : ℤ) : Option ℕ :=
  match bexp D K m ((L, 0), 0) with
  | some y =>
    let δ := (y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs + y.2
    if 2 * δ ≤ D then some (2 * δ) else none
  | none => none

theorem logErr_sound {D K m p : ℕ} (hD : 0 < D) (hK : 0 < K) (hp : 1 ≤ p) {L : ℤ} {e : ℕ}
    (h : logErr D K m p L = some e) : |(D : ℝ) * Real.log p - L| ≤ (e : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold logErr at h
  cases hy : bexp D K m ((L, 0), 0) with
  | none => rw [hy] at h; exact absurd h (by simp)
  | some y =>
    rw [hy] at h
    simp only at h
    split_ifs at h with hδ
    have he := Option.some.inj h
    set l : ℝ := (L : ℝ) / D with hl
    have hrep : Rp D ((L, 0), 0) ((l : ℂ)) := by
      unfold Rp Ap gz
      have : (D : ℂ) * ((l : ℂ)) - (((L : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) = 0 := by
        rw [hl]; push_cast; field_simp; ring
      rw [this]; simp
    have hexp := bexp_sound hD hK hrep hy
    unfold Rp Ap at hexp
    rw [← Complex.ofReal_exp] at hexp
    set δ : ℕ := (y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs + y.2 with hδdef
    have h1 : ‖gz y.1 - ((p : ℝ) * D : ℝ)‖ ≤
        (((y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs : ℕ) : ℝ) := by
      have e1 : gz y.1 - ((p : ℝ) * D : ℝ) = gz (y.1.1 - (p : ℤ) * (D : ℤ), y.1.2) := by
        simp only [gz]; push_cast; ring
      rw [e1]
      exact norm_gz_le _
    have h2 : |(D : ℝ) * Real.exp l - (p : ℝ) * D| ≤ (δ : ℝ) := by
      have e2 : (((D : ℝ) * Real.exp l - (p : ℝ) * D : ℝ) : ℂ) =
          ((D : ℂ) * ((Real.exp l : ℝ) : ℂ) - gz y.1) + (gz y.1 - ((p : ℝ) * D : ℝ)) := by
        push_cast; ring
      have := congrArg norm e2
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [this, hδdef]
      refine (norm_add_le _ _).trans ?_
      push_cast at h1 hexp ⊢
      linarith
    have h3 : |Real.exp l - p| ≤ (δ : ℝ) / D := by
      have e3 : (D : ℝ) * Real.exp l - (p : ℝ) * D = D * (Real.exp l - p) := by ring
      rw [e3, abs_mul, abs_of_pos hDr] at h2
      rw [le_div_iff₀ hDr]; linarith
    have hδ' : (δ : ℝ) / D ≤ 1 / 2 := by
      rw [div_le_iff₀ hDr]
      have : ((2 * δ : ℕ) : ℝ) ≤ D := by exact_mod_cast hδ
      push_cast at this; linarith
    have h4 := abs_sub_log_le (by exact_mod_cast hp : (1 : ℝ) ≤ p) hδ' h3
    have e4 : (D : ℝ) * Real.log p - L = -(D * (l - Real.log p)) := by
      rw [hl]; field_simp; ring
    rw [e4, abs_neg, abs_mul, abs_of_pos hDr, ← he]
    have : (D : ℝ) * |l - Real.log p| ≤ D * (2 * ((δ : ℝ) / D)) :=
      mul_le_mul_of_nonneg_left h4 hDr.le
    have e5 : (D : ℝ) * (2 * ((δ : ℝ) / D)) = 2 * δ := by field_simp
    push_cast
    linarith

end MertensDisproof
