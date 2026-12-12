import FigureEight.FigureEightOperator

/-!
# Scaled integer data and the exact `Ω` bound

`sc S p x = S^{-p} • val x`. Products, sums, reflection and exact `Ω` (on lists whose entries
are divisible by their index) act on the integer data. `omNum` bounds `‖x/S₁ + Ω (y/S₂)‖` by a
sum of ceiling divisions; it is the only place where a division is rounded.
-/

namespace FigureEight

/-! ### Exact `Ω` on divisible lists -/

/-- `Ω` on a list whose entries are divisible by their index (where `σ ≠ 0`). -/
def lom : ℤ → List ℤ → List ℤ
  | _, [] => []
  | o, a :: l => (sig o * (a / o)) :: lom (o + 1) l

/-- The divisibility condition for `lom`. -/
def ldiv : ℤ → List ℤ → Bool
  | _, [] => true
  | o, a :: l => (sig o == 0 || a % o == 0) && ldiv (o + 1) l

theorem om_mul_of (o a : ℤ) (h : (sig o == 0 || a % o == 0) = true) :
    om o * (a : ℝ) = ((sig o * (a / o) : ℤ) : ℝ) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  by_cases hs : sig o = 0
  · simp [om, hs]
  · have hmod : a % o = 0 := h.resolve_left hs
    have ho : o ≠ 0 := by
      rintro rfl
      exact hs sig_zero
    have hdvd : o ∣ a := Int.dvd_of_emod_eq_zero hmod
    obtain ⟨q, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left q ho]
    unfold om
    have ho' : (o : ℝ) ≠ 0 := by exact_mod_cast ho
    push_cast
    field_simp

theorem omL_toL_lom : ∀ (o : ℤ) (l : List ℤ), ldiv o l = true →
    omL (toL o l) = toL o (lom o l) := by
  intro o l
  induction l generalizing o with
  | nil => intro _; simp [toL_nil, lom]
  | cons a l ih =>
    intro h
    simp only [ldiv, Bool.and_eq_true] at h
    rw [toL_cons, map_add, map_smul, omL_e, ih _ h.2, lom, toL_cons, smul_smul, mul_comm,
      om_mul_of o a h.1]

/-- Exact `Ω` on a pair. -/
def fom (x : FS) : FS := (x.1, lom x.1 x.2)

theorem omL_val_fom (x : FS) (h : ldiv x.1 x.2 = true) : omL (val x) = val (fom x) :=
  omL_toL_lom x.1 x.2 h

/-! ### Scaled values -/

/-- `S^{-p} • val x`. -/
noncomputable def sc (S p : ℕ) (x : FS) : L := (((S : ℝ) ^ p)⁻¹) • val x

theorem sc_add (S p : ℕ) (x y : FS) : sc S p x + sc S p y = sc S p (fadd x y) := by
  simp only [sc, val_fadd, smul_add]

theorem sc_mul (S p q : ℕ) (x y : FS) : sc S p x * sc S q y = sc S (p + q) (fmul x y) := by
  simp only [sc, val_fmul, smul_mul_smul_comm, pow_add, mul_inv]

theorem sc_neg (S p : ℕ) (x : FS) : -sc S p x = sc S p (fneg x) := by
  simp only [sc, val_fneg, smul_neg]

theorem sc_smul (S p : ℕ) (q : ℤ) (x : FS) : (q : ℝ) • sc S p x = sc S p (fsmul q x) := by
  simp only [sc, val_fsmul, smul_smul, mul_comm]

theorem sc_omL (S p : ℕ) (x : FS) (h : ldiv x.1 x.2 = true) :
    omL (sc S p x) = sc S p (fom x) := by
  simp only [sc, map_smul, omL_val_fom x h]

theorem sc_R (S p : ℕ) (x : FS) : R (sc S p x) = sc S p (frefl x) := by
  simp only [sc, R_smul, val_frefl]

theorem norm_sc_le (S p : ℕ) (hS : 0 < S) (x : FS) :
    ‖sc S p x‖ ≤ (lnorm x.2 : ℝ) / (S : ℝ) ^ p := by
  unfold sc
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_val_le x) (by positivity)

theorem e_eq_sc (S p : ℕ) (hS : 0 < S) (j : ℤ) :
    e j = sc S p (fsingle j ((S ^ p : ℕ) : ℤ)) := by
  rw [sc, val_fsingle, smul_smul]
  have : ((S : ℝ) ^ p)⁻¹ * (((S ^ p : ℕ) : ℤ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [this, one_smul]

theorem one_eq_sc (S p : ℕ) (hS : 0 < S) : (1 : L) = sc S p (fsingle 0 ((S ^ p : ℕ) : ℤ)) := by
  rw [← e_eq_sc S p hS 0, e_zero]

theorem norm_e_mul_le (j : ℤ) (x : L) : ‖e j * x‖ ≤ ‖x‖ := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_e, one_mul]

theorem ofNat_mul_eq_smul (n : ℕ) [n.AtLeastTwo] (x : L) :
    (OfNat.ofNat n : L) * x = (OfNat.ofNat n : ℝ) • x := by
  rw [Algebra.smul_def, map_ofNat]

/-! ### The rounded `Ω` bound -/

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : a ≤ b * cdiv a b := by
    unfold cdiv
    omega
  have : (a : ℝ) ≤ (b : ℝ) * (cdiv a b : ℝ) := by exact_mod_cast h3
  linarith

/-- One term of the bound: `|x/S₁ + ω_o y/S₂| ≤ omTerm / (S₁ S₂)`. -/
def omTerm (S1 S2 : ℕ) (o x y : ℤ) : ℕ :=
  if o = 0 then ((S2 : ℤ) * x).natAbs
  else cdiv ((S2 : ℤ) * o * x + (S1 : ℤ) * sig o * y).natAbs o.natAbs

theorem omTerm_bound (S1 S2 : ℕ) (h1 : 0 < S1) (h2 : 0 < S2) (o x y : ℤ) :
    |(x : ℝ) / S1 + om o * ((y : ℝ) / S2)| ≤ (omTerm S1 S2 o x y : ℝ) / ((S1 : ℝ) * S2) := by
  have h1r : (0 : ℝ) < S1 := by exact_mod_cast h1
  have h2r : (0 : ℝ) < S2 := by exact_mod_cast h2
  unfold omTerm
  split_ifs with ho
  · subst ho
    rw [om_zero, zero_mul, add_zero, Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [abs_mul, abs_of_pos h2r, abs_div, abs_of_pos h1r]
    apply le_of_eq
    field_simp
  · have hop : 0 < o.natAbs := Int.natAbs_pos.mpr ho
    have hor : (0 : ℝ) < (o.natAbs : ℝ) := by exact_mod_cast hop
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (le_cdiv _ _ hop) (by positivity))
    have hoabs : (o.natAbs : ℝ) = |(o : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have ho' : (o : ℝ) ≠ 0 := by exact_mod_cast ho
    have key : (x : ℝ) / S1 + om o * ((y : ℝ) / S2) =
        (((S2 : ℤ) * o * x + (S1 : ℤ) * sig o * y : ℤ) : ℝ) / ((o : ℝ) * S1 * S2) := by
      unfold om
      push_cast
      field_simp
    rw [key, abs_div, Nat.cast_natAbs, Int.cast_abs, hoabs, abs_mul, abs_mul,
      abs_of_pos h1r, abs_of_pos h2r]
    apply le_of_eq
    field_simp

theorem toL_headD (o : ℤ) (l : List ℤ) :
    toL o l = ((l.headD 0 : ℤ) : ℝ) • e o + toL (o + 1) l.tail := by
  cases l with
  | nil => simp [toL_nil]
  | cons a l => rfl

/-- The bound over a list of `y` alone. -/
def omY (S1 S2 : ℕ) : ℤ → List ℤ → ℕ
  | _, [] => 0
  | o, y :: ys => omTerm S1 S2 o 0 y + omY S1 S2 (o + 1) ys

/-- The bound over aligned lists. -/
def omAux (S1 S2 : ℕ) : ℤ → List ℤ → List ℤ → ℕ
  | o, [], ys => omY S1 S2 o ys
  | o, x :: xs, ys => omTerm S1 S2 o x (ys.headD 0) + omAux S1 S2 (o + 1) xs ys.tail

theorem term_norm (S1 S2 : ℕ) (o x y : ℤ) :
    ((S1 : ℝ)⁻¹ • ((x : ℝ) • e o)) + omL (((S2 : ℝ)⁻¹) • ((y : ℝ) • e o)) =
      ((x : ℝ) / S1 + om o * ((y : ℝ) / S2)) • e o := by
  rw [map_smul, map_smul, omL_e, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem omY_sound (S1 S2 : ℕ) (h1 : 0 < S1) (h2 : 0 < S2) :
    ∀ (o : ℤ) (ys : List ℤ),
      ‖omL (((S2 : ℝ)⁻¹) • toL o ys)‖ ≤ (omY S1 S2 o ys : ℝ) / ((S1 : ℝ) * S2) := by
  intro o ys
  induction ys generalizing o with
  | nil => simp [toL_nil, omY]
  | cons y ys ih =>
    rw [toL_cons, smul_add, map_add, omY, Nat.cast_add, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    have := term_norm S1 S2 o 0 y
    simp only [Int.cast_zero, zero_smul, smul_zero, zero_add, zero_div] at this
    rw [this, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    have hb := omTerm_bound S1 S2 h1 h2 o 0 y
    simpa using hb

theorem omAux_sound (S1 S2 : ℕ) (h1 : 0 < S1) (h2 : 0 < S2) :
    ∀ (o : ℤ) (xs ys : List ℤ),
      ‖((S1 : ℝ)⁻¹) • toL o xs + omL (((S2 : ℝ)⁻¹) • toL o ys)‖ ≤
        (omAux S1 S2 o xs ys : ℝ) / ((S1 : ℝ) * S2) := by
  intro o xs
  induction xs generalizing o with
  | nil =>
    intro ys
    simp only [toL_nil, smul_zero, zero_add, omAux]
    exact omY_sound S1 S2 h1 h2 o ys
  | cons x xs ih =>
    intro ys
    rw [toL_cons, toL_headD o ys, omAux, Nat.cast_add, add_div]
    have e1 : ((S1 : ℝ)⁻¹) • ((x : ℝ) • e o + toL (o + 1) xs) +
        omL (((S2 : ℝ)⁻¹) • (((ys.headD 0 : ℤ) : ℝ) • e o + toL (o + 1) ys.tail)) =
        (((S1 : ℝ)⁻¹ • ((x : ℝ) • e o)) + omL (((S2 : ℝ)⁻¹) • (((ys.headD 0 : ℤ) : ℝ) • e o))) +
        (((S1 : ℝ)⁻¹) • toL (o + 1) xs + omL (((S2 : ℝ)⁻¹) • toL (o + 1) ys.tail)) := by
      rw [smul_add, smul_add, map_add]
      abel
    rw [e1, term_norm]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _ _))
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact omTerm_bound S1 S2 h1 h2 o x _

/-- The rounded bound for `‖x / S₁ + Ω (y / S₂)‖`. -/
def omNum (S1 S2 : ℕ) (x y : FS) : ℕ :=
  omAux S1 S2 (min x.1 y.1) (zeros (x.1 - min x.1 y.1).toNat x.2)
    (zeros (y.1 - min x.1 y.1).toNat y.2)

theorem omNum_sound (S1 S2 : ℕ) (h1 : 0 < S1) (h2 : 0 < S2) (x y : FS) :
    ‖((S1 : ℝ)⁻¹) • val x + omL (((S2 : ℝ)⁻¹) • val y)‖ ≤
      (omNum S1 S2 x y : ℝ) / ((S1 : ℝ) * S2) := by
  have hx : val x = toL (min x.1 y.1) (zeros (x.1 - min x.1 y.1).toNat x.2) := by
    rw [toL_zeros]
    unfold val
    congr 1
    omega
  have hy : val y = toL (min x.1 y.1) (zeros (y.1 - min x.1 y.1).toNat y.2) := by
    rw [toL_zeros]
    unfold val
    congr 1
    omega
  rw [hx, hy]
  exact omAux_sound S1 S2 h1 h2 _ _ _

/-- The same bound in terms of `sc`. -/
theorem omNum_sound_sc (S p q : ℕ) (hS : 0 < S) (x y : FS) :
    ‖sc S p x + omL (sc S q y)‖ ≤ (omNum (S ^ p) (S ^ q) x y : ℝ) / ((S : ℝ) ^ (p + q)) := by
  have h := omNum_sound (S ^ p) (S ^ q) (by positivity) (by positivity) x y
  unfold sc
  push_cast at h
  rwa [pow_add]

end FigureEight
