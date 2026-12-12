module

public import MertensDisproof.MertensDisproofBall

@[expose] public section

/-!
# Polynomial enclosures on the unit disc

A *Taylor model* is a list of Gaussian integers `cs` and a radius `E`.  It encloses a function
`F : ℂ → ℂ` when `‖F v - ∑ cs_k v^k‖ ≤ E` for every `v` in the closed unit disc.  The
operations are computable on integers; each has a soundness lemma.
-/

namespace MertensDisproof

open Complex

/-- Horner evaluation of a coefficient list. -/
noncomputable def pev : List ℂ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, v => c + v * pev cs v

/-- Evaluation of a list of Gaussian integers. -/
noncomputable def gpev (cs : List GI) (v : ℂ) : ℂ := pev (cs.map gz) v

@[simp] theorem gpev_nil (v : ℂ) : gpev [] v = 0 := rfl

@[simp] theorem gpev_cons (c : GI) (cs : List GI) (v : ℂ) :
    gpev (c :: cs) v = gz c + v * gpev cs v := rfl

/-- Sum of the 1-norms of the coefficients. -/
def l1 : List GI → ℕ
  | [] => 0
  | c :: cs => n1 c + l1 cs

theorem norm_gpev_le (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖gpev cs v‖ ≤ (l1 cs : ℝ) := by
  induction cs with
  | nil => simp [l1]
  | cons c cs ih =>
    rw [gpev_cons, l1, Nat.cast_add]
    calc ‖gz c + v * gpev cs v‖ ≤ ‖gz c‖ + ‖v * gpev cs v‖ := norm_add_le _ _
      _ ≤ (n1 c : ℝ) + 1 * (l1 cs : ℝ) := by
          rw [norm_mul]
          exact add_le_add (norm_gz_le c) (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by ring

theorem gz_zero : gz (0, 0) = 0 := by simp [gz]

/-- Multiplication of a Gaussian integer by an integer. -/
def gsmul (a : ℤ) (c : GI) : GI := (a * c.1, a * c.2)

theorem gz_gsmul (a : ℤ) (c : GI) : gz (gsmul a c) = (a : ℂ) * gz c := by
  simp only [gz, gsmul]; push_cast; ring

/-- Multiplication by `-i`. -/
def grot (c : GI) : GI := (c.2, -c.1)

theorem gz_grot (c : GI) : gz (grot c) = -I * gz c := by
  simp only [gz, grot]; push_cast
  linear_combination (c.2 : ℂ) * Complex.I_mul_I

theorem n1_grot (c : GI) : n1 (grot c) = n1 c := by
  simp only [n1, grot, Int.natAbs_neg]; omega

/-! ### Polynomial arithmetic -/

def padd : List GI → List GI → List GI
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => gadd a b :: padd as bs

theorem gpev_padd (a b : List GI) (v : ℂ) : gpev (padd a b) v = gpev a v + gpev b v := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons a as ih =>
    cases b with
    | nil => simp [padd]
    | cons b bs =>
      simp only [padd, gpev_cons, gz_gadd, ih]; ring

def psmul (a : GI) (b : List GI) : List GI := b.map (gmul a)

theorem gpev_psmul (a : GI) (b : List GI) (v : ℂ) : gpev (psmul a b) v = gz a * gpev b v := by
  induction b with
  | nil => simp [psmul]
  | cons b bs ih =>
    have : psmul a (b :: bs) = gmul a b :: psmul a bs := rfl
    rw [this, gpev_cons, gpev_cons, gz_gmul, ih]; ring

def pmul : List GI → List GI → List GI
  | [], _ => []
  | a :: as, b => padd (psmul a b) ((0, 0) :: pmul as b)

theorem gpev_pmul (a b : List GI) (v : ℂ) : gpev (pmul a b) v = gpev a v * gpev b v := by
  induction a with
  | nil => simp [pmul]
  | cons a as ih =>
    simp only [pmul, gpev_padd, gpev_psmul, gpev_cons, gz_zero, ih]; ring

def pdiv (K : ℕ) (cs : List GI) : List GI := cs.map (fun c => gdiv c K)

theorem length_pdiv (K : ℕ) (cs : List GI) : (pdiv K cs).length = cs.length := by
  simp [pdiv]

theorem gpev_pdiv_err {K : ℕ} (hK : 0 < K) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev cs v / (K : ℂ) - gpev (pdiv K cs) v‖ ≤ 2 * (cs.length : ℝ) := by
  induction cs with
  | nil => simp [pdiv]
  | cons c cs ih =>
    have e0 : pdiv K (c :: cs) = gdiv c K :: pdiv K cs := rfl
    have e : gpev (c :: cs) v / (K : ℂ) - gpev (pdiv K (c :: cs)) v =
        (gz c / (K : ℂ) - gz (gdiv c K)) + v * (gpev cs v / (K : ℂ) - gpev (pdiv K cs) v) := by
      rw [e0, gpev_cons, gpev_cons]; ring
    rw [e, List.length_cons]
    calc _ ≤ ‖gz c / (K : ℂ) - gz (gdiv c K)‖ +
          ‖v * (gpev cs v / (K : ℂ) - gpev (pdiv K cs) v)‖ := norm_add_le _ _
      _ ≤ 2 + 1 * (2 * (cs.length : ℝ)) := by
          rw [norm_mul]
          exact add_le_add (gdiv_err c hK) (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by push_cast; ring

theorem gpev_take_err (d : ℕ) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev cs v - gpev (cs.take d) v‖ ≤ (l1 (cs.drop d) : ℝ) := by
  induction d generalizing cs with
  | zero => simpa using norm_gpev_le cs hv
  | succ d ih =>
    cases cs with
    | nil => simp [l1]
    | cons c cs =>
      have e : gpev (c :: cs) v - gpev ((c :: cs).take (d + 1)) v =
          v * (gpev cs v - gpev (cs.take d) v) := by
        rw [List.take_succ_cons, gpev_cons, gpev_cons]; ring
      rw [e, List.drop_succ_cons, norm_mul]
      calc ‖v‖ * ‖gpev cs v - gpev (cs.take d) v‖ ≤ 1 * (l1 (cs.drop d) : ℝ) :=
            mul_le_mul hv (ih cs) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _

/-! ### Taylor models -/

/-- `F` is within `E` of the polynomial `cs` on the closed unit disc. -/
def TM (cs : List GI) (E : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ v : ℂ, ‖v‖ ≤ 1 → ‖F v - gpev cs v‖ ≤ (E : ℝ)

theorem TM.weaken {cs : List GI} {E E' : ℕ} {F : ℂ → ℂ} (h : TM cs E F) (he : E ≤ E') :
    TM cs E' F := fun v hv => (h v hv).trans (by exact_mod_cast he)

theorem TM.congr {cs : List GI} {E : ℕ} {F G : ℂ → ℂ} (h : TM cs E F)
    (hFG : ∀ v : ℂ, ‖v‖ ≤ 1 → G v = F v) : TM cs E G := fun v hv => by
  rw [hFG v hv]; exact h v hv

theorem TM.norm_le {cs : List GI} {E : ℕ} {F : ℂ → ℂ} (h : TM cs E F) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖F v‖ ≤ ((l1 cs + E : ℕ) : ℝ) := by
  have e : F v = (F v - gpev cs v) + gpev cs v := by ring
  rw [e, Nat.cast_add]
  exact (norm_add_le _ _).trans (by linarith [h v hv, norm_gpev_le cs hv])

theorem TM.const {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : TM [c] e (fun _ => W) := by
  intro v _
  unfold Ap at h
  simpa [gpev, pev] using h

theorem TM.add {a b : List GI} {Ea Eb : ℕ} {F G : ℂ → ℂ} (ha : TM a Ea F) (hb : TM b Eb G) :
    TM (padd a b) (Ea + Eb) (fun v => F v + G v) := by
  intro v hv
  have e : F v + G v - gpev (padd a b) v = (F v - gpev a v) + (G v - gpev b v) := by
    rw [gpev_padd]; ring
  rw [e, Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add (ha v hv) (hb v hv))

/-- Sum of two models. -/
def tadd (a b : List GI × ℕ) : List GI × ℕ := (padd a.1 b.1, a.2 + b.2)

theorem TM.tadd {a b : List GI × ℕ} {F G : ℂ → ℂ} (ha : TM a.1 a.2 F) (hb : TM b.1 b.2 G) :
    TM (tadd a b).1 (tadd a b).2 (fun v => F v + G v) := TM.add ha hb

/-- Product of two models at scale `D`, truncated after degree `d`. -/
def tmul (D d : ℕ) (a b : List GI × ℕ) : List GI × ℕ :=
  let pr := pdiv D (pmul a.1 b.1)
  (pr.take (d + 1),
    (l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D + 1 + 2 * pr.length + l1 (pr.drop (d + 1)))

theorem TM.mul {D : ℕ} (hD : 0 < D) (d : ℕ) {a b : List GI × ℕ} {F G : ℂ → ℂ}
    (ha : TM a.1 a.2 (fun v => (D : ℂ) * F v)) (hb : TM b.1 b.2 (fun v => (D : ℂ) * G v)) :
    TM (tmul D d a b).1 (tmul D d a b).2 (fun v => (D : ℂ) * (F v * G v)) := by
  intro v hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = pdiv D (pmul a.1 b.1) := ⟨_, rfl⟩
  have h1 := ha v hv
  have h2 := hb v hv
  have ka := norm_gpev_le a.1 hv
  have kb := norm_gpev_le b.1 hv
  simp only at h1 h2
  have e1 : (D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v =
      gpev a.1 v * ((D : ℂ) * G v - gpev b.1 v) + gpev b.1 v * ((D : ℂ) * F v - gpev a.1 v) +
        ((D : ℂ) * F v - gpev a.1 v) * ((D : ℂ) * G v - gpev b.1 v) := by ring
  have k1 : ‖(D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v‖ ≤
      ((l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2 : ℕ) : ℝ) := by
    rw [e1]
    have m1 := mul_le_mul ka h2 (norm_nonneg _) (Nat.cast_nonneg _)
    have m2 := mul_le_mul kb h1 (norm_nonneg _) (Nat.cast_nonneg _)
    have m3 := mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ ‖gpev a.1 v * ((D : ℂ) * G v - gpev b.1 v)‖ +
          ‖gpev b.1 v * ((D : ℂ) * F v - gpev a.1 v)‖ +
          ‖((D : ℂ) * F v - gpev a.1 v) * ((D : ℂ) * G v - gpev b.1 v)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [norm_mul, norm_mul, norm_mul]; push_cast; linarith
  have k2 : ‖(D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)‖ ≤
      (((l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D : ℕ) : ℝ) + 1 := by
    have e2 : (D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ) =
        ((D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v) / (D : ℂ) := by
      rw [gpev_pmul]; field_simp
    rw [e2, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right k1 hDr.le).trans (real_div_le_nat_div_succ _ hD)
  have k3 := gpev_pdiv_err hD (pmul a.1 b.1) hv
  have k4 := gpev_take_err (d + 1) pr hv
  have hlen : (pr.length : ℝ) = ((pmul a.1 b.1).length : ℝ) := by rw [hpr, length_pdiv]
  have e3 : (D : ℂ) * (F v * G v) - gpev (pr.take (d + 1)) v =
      ((D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)) +
        (gpev (pmul a.1 b.1) v / (D : ℂ) - gpev pr v) + (gpev pr v - gpev (pr.take (d + 1)) v) := by
    ring
  have hgoal : (tmul D d a b) = (pr.take (d + 1),
      (l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D + 1 + 2 * pr.length + l1 (pr.drop (d + 1))) := by
    rw [hpr]; rfl
  rw [hgoal]
  simp only
  rw [e3]
  rw [← hpr] at k3
  calc _ ≤ ‖(D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)‖ +
        ‖gpev (pmul a.1 b.1) v / (D : ℂ) - gpev pr v‖ + ‖gpev pr v - gpev (pr.take (d + 1)) v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by push_cast; linarith

/-- Multiplication of a model by the rational `num / den`. -/
def tscal (num : ℤ) (den : ℕ) (a : List GI × ℕ) : List GI × ℕ :=
  (pdiv den (a.1.map (gsmul num)), (num.natAbs * a.2) / den + 1 + 2 * a.1.length)

theorem gpev_map_gsmul (num : ℤ) (cs : List GI) (v : ℂ) :
    gpev (cs.map (gsmul num)) v = (num : ℂ) * gpev cs v := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, gpev_cons, gpev_cons, gz_gsmul, ih]; ring

theorem TM.scal {num : ℤ} {den : ℕ} (hden : 0 < den) {a : List GI × ℕ} {F : ℂ → ℂ}
    (ha : TM a.1 a.2 F) :
    TM (tscal num den a).1 (tscal num den a).2 (fun v => (num : ℂ) / (den : ℂ) * F v) := by
  intro v hv
  have hdr : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 := ha v hv
  have k1 : ‖(num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ)‖ ≤
      (((num.natAbs * a.2) / den : ℕ) : ℝ) + 1 := by
    have e : (num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ) =
        (num : ℂ) * (F v - gpev a.1 v) / (den : ℂ) := by
      rw [gpev_map_gsmul]; ring
    rw [e, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have hn : |(num : ℝ)| = (num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have : |(num : ℝ)| * ‖F v - gpev a.1 v‖ ≤ ((num.natAbs * a.2 : ℕ) : ℝ) := by
      rw [hn]; push_cast
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    exact (div_le_div_of_nonneg_right this hdr.le).trans (real_div_le_nat_div_succ _ hden)
  have k2 := gpev_pdiv_err hden (a.1.map (gsmul num)) hv
  rw [List.length_map] at k2
  have e3 : (num : ℂ) / (den : ℂ) * F v - gpev (pdiv den (a.1.map (gsmul num))) v =
      ((num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ)) +
        (gpev (a.1.map (gsmul num)) v / (den : ℂ) - gpev (pdiv den (a.1.map (gsmul num))) v) := by
    ring
  simp only [tscal]
  rw [e3]
  exact (norm_add_le _ _).trans (by push_cast; linarith)

/-! ### Scalar operations on approximations -/

theorem Ap.smul {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) {L : ℤ} {eL : ℕ} {lam : ℝ}
    (hl : |lam - L| ≤ (eL : ℝ)) :
    Ap (gsmul L c) (L.natAbs * e + n1 c * eL + e * eL) ((lam : ℂ) * W) := by
  unfold Ap at *
  rw [gz_gsmul]
  have e1 : (lam : ℂ) * W - (L : ℂ) * gz c =
      (L : ℂ) * (W - gz c) + ((lam - L : ℝ) : ℂ) * gz c + ((lam - L : ℝ) : ℂ) * (W - gz c) := by
    push_cast; ring
  have hL : ‖(L : ℂ)‖ = (L.natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have m1 : ‖(L : ℂ) * (W - gz c)‖ ≤ (L.natAbs : ℝ) * e := by
    rw [norm_mul, hL]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have m2 : ‖((lam - L : ℝ) : ℂ) * gz c‖ ≤ (n1 c : ℝ) * eL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (norm_gz_le c) hl (abs_nonneg _) (Nat.cast_nonneg _)
  have m3 : ‖((lam - L : ℝ) : ℂ) * (W - gz c)‖ ≤ (e : ℝ) * eL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul h hl (abs_nonneg _) (Nat.cast_nonneg _)
  rw [e1]
  calc _ ≤ ‖(L : ℂ) * (W - gz c)‖ + ‖((lam - L : ℝ) : ℂ) * gz c‖ +
        ‖((lam - L : ℝ) : ℂ) * (W - gz c)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by simp only [Nat.cast_add, Nat.cast_mul]; linarith

theorem Ap.rot {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : Ap (grot c) e (-I * W) := by
  unfold Ap at *
  rw [gz_grot, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact h

theorem Ap.smulZ {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) (a : ℤ) :
    Ap (gsmul a c) (a.natAbs * e) ((a : ℂ) * W) := by
  unfold Ap at *
  rw [gz_gsmul, ← mul_sub, norm_mul, Complex.norm_intCast]
  have : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]; push_cast
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-! ### The exponential series `W * exp (x v)` -/

/-- Coefficient balls of `W * exp (-i (ℓ / R) v)`: each is the previous one times
`-i L / (D R (k+1))`. -/
def expCoef (L : ℤ) (eL DR : ℕ) : ℕ → ℕ → GI → ℕ → List (GI × ℕ)
  | 0, _, _, _ => []
  | m + 1, k, c, e =>
    (c, e) :: expCoef L eL DR m (k + 1) (gdiv (grot (gsmul L c)) (DR * (k + 1)))
      ((L.natAbs * e + n1 c * eL + e * eL) / (DR * (k + 1)) + 3)

/-- The exact coefficients. -/
noncomputable def expTrue (x : ℂ) : ℕ → ℕ → ℂ → List ℂ
  | 0, _, _ => []
  | m + 1, k, W => W :: expTrue x m (k + 1) (W * x / ((k + 1 : ℕ) : ℂ))

theorem length_expTrue (x : ℂ) (m k : ℕ) (W : ℂ) : (expTrue x m k W).length = m := by
  induction m generalizing k W with
  | zero => rfl
  | succ m ih => simp [expTrue, ih]

theorem pev_expTrue (x : ℂ) (m k : ℕ) (W v : ℂ) :
    pev (expTrue x m k W) v = W * Hs k m (x * v) := by
  induction m generalizing k W with
  | zero => simp [expTrue, pev, Hs]
  | succ m ih =>
    rw [expTrue, pev, ih, Hs_succ]
    have hk : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp

theorem expTrue_succ (x : ℂ) (m k : ℕ) (W : ℂ) :
    expTrue x (m + 1) k W =
      expTrue x m k W ++ [W * x ^ m * (k.factorial : ℂ) / ((k + m).factorial : ℂ)] := by
  induction m generalizing k W with
  | zero =>
    have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp [expTrue, hk]
  | succ m ih =>
    have h1 : expTrue x (m + 1 + 1) k W =
        W :: expTrue x (m + 1) (k + 1) (W * x / ((k + 1 : ℕ) : ℂ)) := rfl
    have h2 : expTrue x (m + 1) k W = W :: expTrue x m (k + 1) (W * x / ((k + 1 : ℕ) : ℂ)) := rfl
    rw [h1, ih, h2, List.cons_append]
    congr 2
    have hk1 : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hf : (((k + 1 + m).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have e1 : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e2 : k + (m + 1) = k + 1 + m := by omega
    rw [e2, e1, pow_succ]
    field_simp

theorem expCoef_sound {D R : ℕ} (hD : 0 < D) (hR : 0 < R) {L : ℤ} {eL : ℕ} {ell : ℝ}
    (hL : |(D : ℝ) * ell - L| ≤ (eL : ℝ)) (m : ℕ) :
    ∀ (k : ℕ) (c : GI) (e : ℕ) (W : ℂ), Ap c e W →
      List.Forall₂ (fun (b : GI × ℕ) (z : ℂ) => Ap b.1 b.2 z)
        (expCoef L eL (D * R) m k c e) (expTrue (-I * ((ell : ℂ) / (R : ℂ))) m k W) := by
  induction m with
  | zero => intro k c e W _; exact List.Forall₂.nil
  | succ m ih =>
    intro k c e W h
    refine List.Forall₂.cons h (ih (k + 1) _ _ _ ?_)
    have hpos : 0 < D * R * (k + 1) := Nat.mul_pos (Nat.mul_pos hD hR) (Nat.succ_pos k)
    have h1 := ((h.smul hL).rot).div hpos
    have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hk : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have e1 : W * (-I * ((ell : ℂ) / (R : ℂ))) / ((k + 1 : ℕ) : ℂ) =
        -I * ((((D : ℝ) * ell : ℝ) : ℂ) * W) / ((D * R * (k + 1) : ℕ) : ℂ) := by
      push_cast; field_simp
    rw [e1]
    exact h1

theorem pev_sub_le {bs : List (GI × ℕ)} {zs : List ℂ}
    (h : List.Forall₂ (fun (b : GI × ℕ) (z : ℂ) => Ap b.1 b.2 z) bs zs) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖pev zs v - gpev (bs.map Prod.fst) v‖ ≤ (((bs.map Prod.snd).sum : ℕ) : ℝ) := by
  induction h with
  | nil => simp [pev]
  | @cons b z bs zs hb _ ih =>
    have e : pev (z :: zs) v - gpev ((b :: bs).map Prod.fst) v =
        (z - gz b.1) + v * (pev zs v - gpev (bs.map Prod.fst) v) := by
      rw [List.map_cons, gpev_cons, pev]; ring
    rw [e, List.map_cons, List.sum_cons, Nat.cast_add]
    calc _ ≤ ‖z - gz b.1‖ + ‖v * (pev zs v - gpev (bs.map Prod.fst) v)‖ := norm_add_le _ _
      _ ≤ (b.2 : ℝ) + 1 * (((bs.map Prod.snd).sum : ℕ) : ℝ) := by
          rw [norm_mul]
          exact add_le_add hb (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by ring

/-- The model of `W * exp (-i (ℓ / R) v)` of degree `d`. -/
def termTM (L : ℤ) (eL DR d : ℕ) (c : GI) (e : ℕ) : List GI × ℕ :=
  let l := expCoef L eL DR (d + 2) 0 c e
  (((l.take (d + 1)).map Prod.fst),
    ((l.take (d + 1)).map Prod.snd).sum + 2 * ((l.drop (d + 1)).map (fun b => n1 b.1 + b.2)).sum)

theorem termTM_sound {D R : ℕ} (hD : 0 < D) (hR : 0 < R) {L : ℤ} {eL : ℕ} {ell : ℝ}
    (hL : |(D : ℝ) * ell - L| ≤ (eL : ℝ)) (d : ℕ) (hcond : 2 * (L.natAbs + eL) ≤ D * R * (d + 2))
    {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) :
    TM (termTM L eL (D * R) d c e).1 (termTM L eL (D * R) d c e).2
      (fun v => W * cexp (-I * ((ell : ℂ) / (R : ℂ)) * v)) := by
  intro v hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = -I * ((ell : ℂ) / (R : ℂ)) := ⟨_, rfl⟩
  have hF := expCoef_sound hD hR hL (d + 2) 0 c e W h
  rw [← hx] at hF ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = expCoef L eL (D * R) (d + 2) 0 c e := ⟨_, rfl⟩
  rw [← hl] at hF
  have hsplit := expTrue_succ x (d + 1) 0 W
  have hlenT : (expTrue x (d + 1) 0 W).length = d + 1 := length_expTrue _ _ _ _
  have htake : (expTrue x (d + 2) 0 W).take (d + 1) = expTrue x (d + 1) 0 W := by
    rw [hsplit, List.take_left' hlenT]
  have hdrop : (expTrue x (d + 2) 0 W).drop (d + 1) =
      [W * x ^ (d + 1) * ((0 : ℕ).factorial : ℂ) / ((0 + (d + 1)).factorial : ℂ)] := by
    rw [hsplit, List.drop_left' hlenT]
  have hF1 := List.forall₂_take (d + 1) hF
  have hF2 := List.forall₂_drop (d + 1) hF
  rw [htake] at hF1
  rw [hdrop] at hF2
  have k1 := pev_sub_le hF1 hv
  -- the last coefficient
  obtain ⟨b, hb⟩ : ∃ b, l.drop (d + 1) = [b] := by
    cases hdl : l.drop (d + 1) with
    | nil => rw [hdl] at hF2; cases hF2
    | cons b t =>
      rw [hdl] at hF2
      cases hF2 with
      | cons _ ht => cases ht; exact ⟨b, rfl⟩
  rw [hb] at hF2
  have hlast : Ap b.1 b.2 (W * x ^ (d + 1) * ((0 : ℕ).factorial : ℂ) /
      ((0 + (d + 1)).factorial : ℂ)) := by
    cases hF2 with
    | cons h' _ => exact h'
  have k2 := hlast.norm_le
  rw [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at k2
  -- the tail of the exponential series
  have hxn : ‖x‖ = |ell| / R := by
    rw [hx, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs]
  have hell : |ell| / R ≤ ((d + 2 : ℕ) : ℝ) / 2 := by
    have h3 : (D : ℝ) * |ell| ≤ (L.natAbs : ℝ) + eL := by
      have h4 : |(D : ℝ) * ell| ≤ |(L : ℝ)| + eL := by
        have := abs_sub_abs_le_abs_sub ((D : ℝ) * ell) (L : ℝ)
        linarith
      rw [abs_mul, abs_of_pos hDr] at h4
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have h5 : ((2 * (L.natAbs + eL) : ℕ) : ℝ) ≤ ((D * R * (d + 2) : ℕ) : ℝ) := by
      exact_mod_cast hcond
    push_cast at h5 ⊢
    rw [div_le_div_iff₀ hRr (by norm_num : (0 : ℝ) < 2)]
    have h6 : (D : ℝ) * (|ell| * 2) ≤ D * ((d + 2) * R) := by nlinarith
    exact le_of_mul_le_mul_left h6 hDr
  have hxv : ‖x * v‖ / ((d + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, hxn]
    have h7 : |ell| / R * ‖v‖ ≤ |ell| / R := mul_le_of_le_one_right (by positivity) hv
    have h8 : (0 : ℝ) < ((d + 1).succ : ℝ) := by positivity
    rw [div_le_iff₀ h8]
    have h9 : (((d + 1).succ : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) := rfl
    rw [h9]; linarith
  have k3 := Complex.exp_bound' hxv
  have k4 : ‖W * cexp (x * v) - pev (expTrue x (d + 1) 0 W) v‖ ≤
      2 * ((n1 b.1 + b.2 : ℕ) : ℝ) := by
    rw [pev_expTrue, Hs_zero, ← mul_sub, norm_mul]
    have h10 : ‖x * v‖ ^ (d + 1) ≤ ‖x‖ ^ (d + 1) := by
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hv) _
    have h11 : ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ)) ≤ ((n1 b.1 + b.2 : ℕ) : ℝ) := by
      have : ‖W * x ^ (d + 1) / (((d + 1).factorial : ℕ) : ℂ)‖ =
          ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]; ring
      rw [← this]; exact k2
    have hfpos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
    calc ‖W‖ * ‖cexp (x * v) - ∑ m ∈ Finset.range (d + 1), (x * v) ^ m / (m.factorial : ℂ)‖
        ≤ ‖W‖ * (‖x * v‖ ^ (d + 1) / ((d + 1).factorial : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left k3 (norm_nonneg _)
      _ ≤ ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ) * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 hfpos.le) (by norm_num)
      _ = 2 * (‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ))) := by ring
      _ ≤ _ := by linarith
  have hgoal : termTM L eL (D * R) d c e = (((l.take (d + 1)).map Prod.fst),
      ((l.take (d + 1)).map Prod.snd).sum +
        2 * ((l.drop (d + 1)).map (fun b => n1 b.1 + b.2)).sum) := by
    rw [hl]; rfl
  rw [hgoal, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e3 : W * cexp (x * v) - gpev ((l.take (d + 1)).map Prod.fst) v =
      (W * cexp (x * v) - pev (expTrue x (d + 1) 0 W) v) +
        (pev (expTrue x (d + 1) 0 W) v - gpev ((l.take (d + 1)).map Prod.fst) v) := by ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  push_cast at k1 k4 ⊢
  linarith

/-! ### Derivatives and majorants -/

/-- Value, first and second derivative by Horner's rule. -/
noncomputable def pev3 : List ℂ → ℂ → ℂ × ℂ × ℂ
  | [], _ => (0, 0, 0)
  | c :: cs, v =>
    (c + v * (pev3 cs v).1, (pev3 cs v).1 + v * (pev3 cs v).2.1,
      2 * (pev3 cs v).2.1 + v * (pev3 cs v).2.2)

theorem pev3_fst (zs : List ℂ) (v : ℂ) : (pev3 zs v).1 = pev zs v := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [pev3, pev, ih]

theorem hasDerivAt_pev (zs : List ℂ) (v : ℂ) : HasDerivAt (pev zs) (pev3 zs v).2.1 v := by
  induction zs with
  | nil => simpa [pev, pev3] using hasDerivAt_const v (0 : ℂ)
  | cons z zs ih =>
    have h : HasDerivAt (fun y => z + y * pev zs y) (1 * pev zs v + v * (pev3 zs v).2.1) v :=
      ((hasDerivAt_id' v).mul ih).const_add z
    have e : (fun y => z + y * pev zs y) = pev (z :: zs) := by
      funext y; simp [pev]
    rw [e] at h
    convert h using 1
    simp only [pev3, pev3_fst]; ring

theorem hasDerivAt_pev3 (zs : List ℂ) (v : ℂ) :
    HasDerivAt (fun y => (pev3 zs y).2.1) (pev3 zs v).2.2 v := by
  induction zs with
  | nil => simpa [pev3] using hasDerivAt_const v (0 : ℂ)
  | cons z zs ih =>
    have h1 : HasDerivAt (fun y => (pev3 zs y).1) (pev3 zs v).2.1 v := by
      have := hasDerivAt_pev zs v
      have e : (fun y => (pev3 zs y).1) = pev zs := by funext y; exact pev3_fst zs y
      rw [e]; exact this
    have h : HasDerivAt (fun y => (pev3 zs y).1 + y * (pev3 zs y).2.1)
        ((pev3 zs v).2.1 + (1 * (pev3 zs v).2.1 + v * (pev3 zs v).2.2)) v :=
      h1.add ((hasDerivAt_id' v).mul ih)
    have e : (fun y => (pev3 zs y).1 + y * (pev3 zs y).2.1) =
        fun y => (pev3 (z :: zs) y).2.1 := by
      funext y; simp [pev3]
    rw [e] at h
    convert h using 1
    simp only [pev3]; ring

/-- Upper bounds for value, first and second derivative on the disc of radius `a / b`. -/
def maj3 (a b : ℕ) : List GI → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | c :: cs =>
    (n1 c + (a * (maj3 a b cs).1) / b + 1, (maj3 a b cs).1 + (a * (maj3 a b cs).2.1) / b + 1,
      2 * (maj3 a b cs).2.1 + (a * (maj3 a b cs).2.2) / b + 1)

theorem maj3_sound {a b : ℕ} (hb : 0 < b) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ (a : ℝ) / b) :
    ‖(pev3 (cs.map gz) v).1‖ ≤ ((maj3 a b cs).1 : ℝ) ∧
      ‖(pev3 (cs.map gz) v).2.1‖ ≤ ((maj3 a b cs).2.1 : ℝ) ∧
        ‖(pev3 (cs.map gz) v).2.2‖ ≤ ((maj3 a b cs).2.2 : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have key : ∀ (z : ℂ) (m : ℕ), ‖z‖ ≤ (m : ℝ) → ‖v * z‖ ≤ ((a * m / b : ℕ) : ℝ) + 1 := by
    intro z m hz
    have h1 := real_div_le_nat_div_succ (a * m) hb
    have h2 : ‖v * z‖ ≤ (a : ℝ) / b * m := by
      rw [norm_mul]; exact mul_le_mul hv hz (norm_nonneg _) (by positivity)
    have h3 : (a : ℝ) / b * m = ((a * m : ℕ) : ℝ) / b := by push_cast; ring
    linarith
  induction cs with
  | nil => simp [pev3, maj3]
  | cons c cs ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have q1 := key _ _ i1
    have q2 := key _ _ i2
    have q3 := key _ _ i3
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith [norm_gz_le c]
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      push_cast
      linarith

/-- Lower bound for the modulus. -/
def nlow (c : GI) : ℕ := max c.1.natAbs c.2.natAbs

theorem nlow_le (c : GI) : (nlow c : ℝ) ≤ ‖gz c‖ := by
  have h1 : (gz c).re = c.1 := by simp [gz]
  have h2 : (gz c).im = c.2 := by simp [gz]
  have k1 := Complex.abs_re_le_norm (gz c)
  have k2 := Complex.abs_im_le_norm (gz c)
  rw [h1] at k1
  rw [h2] at k2
  unfold nlow
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  exact max_le k1 k2

/-- Balls for the value and derivative of a polynomial at the real point `Mn / Md`. -/
def bev2 (Mn : ℤ) (Md : ℕ) : List GI → (GI × ℕ) × (GI × ℕ)
  | [] => (((0, 0), 0), ((0, 0), 0))
  | c :: cs =>
    ((gadd c (gdiv (gsmul Mn (bev2 Mn Md cs).1.1) Md), (Mn.natAbs * (bev2 Mn Md cs).1.2) / Md + 3),
      (gadd (bev2 Mn Md cs).1.1 (gdiv (gsmul Mn (bev2 Mn Md cs).2.1) Md),
        (bev2 Mn Md cs).1.2 + ((Mn.natAbs * (bev2 Mn Md cs).2.2) / Md + 3)))

theorem bev2_sound (Mn : ℤ) {Md : ℕ} (hMd : 0 < Md) (cs : List GI) :
    Ap (bev2 Mn Md cs).1.1 (bev2 Mn Md cs).1.2
        (pev3 (cs.map gz) ((Mn : ℂ) / (Md : ℂ))).1 ∧
      Ap (bev2 Mn Md cs).2.1 (bev2 Mn Md cs).2.2
        (pev3 (cs.map gz) ((Mn : ℂ) / (Md : ℂ))).2.1 := by
  induction cs with
  | nil => simp [bev2, pev3, Ap, gz]
  | cons c cs ih =>
    obtain ⟨i1, i2⟩ := ih
    have hc : Ap c 0 (gz c) := by simp [Ap]
    have q1 := (i1.smulZ Mn).div hMd
    have q2 := (i2.smulZ Mn).div hMd
    have e1 : ∀ z : ℂ, (Mn : ℂ) * z / (Md : ℂ) = (Mn : ℂ) / (Md : ℂ) * z := fun z => by ring
    rw [e1] at q1 q2
    refine ⟨?_, ?_⟩
    · have := hc.add q1
      simpa only [List.map_cons, pev3, bev2, zero_add] using this
    · have := i1.add q2
      simpa only [List.map_cons, pev3, bev2] using this

end MertensDisproof
