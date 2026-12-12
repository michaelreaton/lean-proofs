import FigureEight.FigureEightAlgebra

/-!
# Finitely supported sequences as integer lists

A pair `(o, l)` of an offset `o : ℤ` and a list `l` of integers stands for the element
`∑ i, l[i] • e (o + i)` of `L`. Addition, convolution, reflection and the sign multiplier
`σ` are computed on lists by structural recursion (so `decide +kernel` can run them); each
comes with a soundness lemma in `L`.
-/

namespace FigureEight

/-- `toR o l = ∑ i, l[i] • e (o + i)` for a real list. -/
noncomputable def toR : ℤ → List ℝ → L
  | _, [] => 0
  | o, x :: l => x • e o + toR (o + 1) l

theorem toR_nil (o : ℤ) : toR o [] = 0 := rfl

theorem toR_cons (o : ℤ) (x : ℝ) (l : List ℝ) : toR o (x :: l) = x • e o + toR (o + 1) l := rfl

/-- The element of an integer list. -/
noncomputable def toL : ℤ → List ℤ → L
  | _, [] => 0
  | o, x :: l => (x : ℝ) • e o + toL (o + 1) l

theorem toL_nil (o : ℤ) : toL o [] = 0 := rfl

theorem toL_cons (o : ℤ) (x : ℤ) (l : List ℤ) :
    toL o (x :: l) = (x : ℝ) • e o + toL (o + 1) l := rfl

/-- Cast an integer list to a real list. -/
def castL : List ℤ → List ℝ
  | [] => []
  | a :: c => (a : ℝ) :: castL c

theorem castL_eq_map (l : List ℤ) : castL l = List.map (fun x : ℤ => (x : ℝ)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [castL, ih, List.map_cons]

theorem castL_length (l : List ℤ) : (castL l).length = l.length := by
  rw [castL_eq_map, List.length_map]

theorem castL_reverse (l : List ℤ) : castL l.reverse = (castL l).reverse := by
  rw [castL_eq_map, castL_eq_map, List.map_reverse]

theorem toL_eq_toR : ∀ (o : ℤ) (l : List ℤ), toL o l = toR o (castL l) := by
  intro o l
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => rw [toL_cons, castL, toR_cons, ih]

theorem e_mul_toR (k : ℤ) : ∀ (o : ℤ) (l : List ℝ), e k * toR o l = toR (k + o) l := by
  intro o l
  induction l generalizing o with
  | nil => simp [toR_nil]
  | cons x l ih =>
    rw [toR_cons, toR_cons, mul_add, mul_smul_comm, e_mul_e, ih]
    congr 2
    ring

theorem e_mul_toL (k o : ℤ) (l : List ℤ) : e k * toL o l = toL (k + o) l := by
  rw [toL_eq_toR, toL_eq_toR, e_mul_toR]

/-! ### List arithmetic -/

/-- Coefficientwise sum. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], d => d
  | a :: c, [] => a :: c
  | a :: c, b :: d => (a + b) :: padd c d

/-- Scalar multiple. -/
def psmul (q : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: c => (q * a) :: psmul q c

/-- Convolution (product of Laurent polynomials). -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: c, d => padd (psmul a d) (0 :: pmul c d)

/-- Negation. -/
def pneg : List ℤ → List ℤ
  | [] => []
  | a :: c => (-a) :: pneg c

/-- `n` zeros in front. -/
def zeros : ℕ → List ℤ → List ℤ
  | 0, l => l
  | n + 1, l => 0 :: zeros n l

theorem toL_padd : ∀ (o : ℤ) (c d : List ℤ), toL o (padd c d) = toL o c + toL o d := by
  intro o c d
  induction c generalizing o d with
  | nil => simp [padd, toL_nil]
  | cons a c ih =>
    cases d with
    | nil => simp [padd, toL_nil]
    | cons b d =>
      simp only [padd, toL_cons, ih]
      push_cast
      rw [add_smul]
      abel

theorem toL_psmul (q : ℤ) : ∀ (o : ℤ) (c : List ℤ), toL o (psmul q c) = (q : ℝ) • toL o c := by
  intro o c
  induction c generalizing o with
  | nil => simp [psmul, toL_nil]
  | cons a c ih =>
    simp only [psmul, toL_cons, ih, smul_add, smul_smul]
    push_cast
    rfl

theorem toL_pneg : ∀ (o : ℤ) (c : List ℤ), toL o (pneg c) = -toL o c := by
  intro o c
  induction c generalizing o with
  | nil => simp [pneg, toL_nil]
  | cons a c ih =>
    simp only [pneg, toL_cons, ih, neg_add]
    push_cast
    rw [neg_smul]

theorem toL_zero_cons (o : ℤ) (l : List ℤ) : toL o (0 :: l) = toL (o + 1) l := by
  rw [toL_cons]
  simp

theorem toL_zeros : ∀ (n : ℕ) (o : ℤ) (l : List ℤ), toL o (zeros n l) = toL (o + n) l := by
  intro n
  induction n with
  | zero => intro o l; simp [zeros]
  | succ n ih =>
    intro o l
    rw [zeros, toL_zero_cons, ih]
    congr 1
    push_cast
    ring

theorem toL_pmul : ∀ (o1 o2 : ℤ) (c d : List ℤ),
    toL o1 c * toL o2 d = toL (o1 + o2) (pmul c d) := by
  intro o1 o2 c d
  induction c generalizing o1 with
  | nil => simp [pmul, toL_nil]
  | cons a c ih =>
    rw [toL_cons, add_mul, smul_mul_assoc, e_mul_toL, ih, pmul, toL_padd, toL_psmul,
      toL_zero_cons]
    congr 2
    ring

/-! ### Offsets: elements as `(offset, list)` pairs -/

/-- A finitely supported integer sequence. -/
abbrev FS := ℤ × List ℤ

/-- Its element of `L`. -/
noncomputable def val (x : FS) : L := toL x.1 x.2

/-- Sum, aligning offsets. -/
def fadd (x y : FS) : FS :=
  if x.1 ≤ y.1 then (x.1, padd x.2 (zeros (y.1 - x.1).toNat y.2))
  else (y.1, padd (zeros (x.1 - y.1).toNat x.2) y.2)

def fmul (x y : FS) : FS := (x.1 + y.1, pmul x.2 y.2)

def fsmul (q : ℤ) (x : FS) : FS := (x.1, psmul q x.2)

def fneg (x : FS) : FS := (x.1, pneg x.2)

theorem val_fadd (x y : FS) : val (fadd x y) = val x + val y := by
  unfold fadd val
  split_ifs with h
  · simp only [toL_padd, toL_zeros]
    congr 2
    omega
  · simp only [toL_padd, toL_zeros]
    congr 2
    omega

theorem val_fmul (x y : FS) : val (fmul x y) = val x * val y := by
  unfold fmul val
  rw [toL_pmul]

theorem val_fsmul (q : ℤ) (x : FS) : val (fsmul q x) = (q : ℝ) • val x := by
  unfold fsmul val
  rw [toL_psmul]

theorem val_fneg (x : FS) : val (fneg x) = -val x := by
  unfold fneg val
  rw [toL_pneg]

/-- The single entry `q` at `k`. -/
def fsingle (k q : ℤ) : FS := (k, [q])

theorem val_fsingle (k q : ℤ) : val (fsingle k q) = (q : ℝ) • e k := by
  simp [val, fsingle, toL_cons, toL_nil]

/-! ### Reflection -/

theorem toR_append (o : ℤ) (l : List ℝ) (x : ℝ) :
    toR o (l ++ [x]) = toR o l + x • e (o + l.length) := by
  induction l generalizing o with
  | nil => simp [toR_cons, toR_nil]
  | cons a l ih =>
    rw [List.cons_append, toR_cons, toR_cons, ih]
    simp only [List.length_cons]
    push_cast
    rw [show o + 1 + (l.length : ℤ) = o + ((l.length : ℤ) + 1) by ring]
    abel

theorem R_toR (o : ℤ) (l : List ℝ) : R (toR o l) = toR (-(o + l.length - 1)) l.reverse := by
  induction l generalizing o with
  | nil => simp [toR_nil, R_zero]
  | cons x l ih =>
    rw [toR_cons, R_add, R_smul, R_e, ih, List.reverse_cons, toR_append]
    simp only [List.length_cons, List.length_reverse]
    push_cast
    rw [add_comm]
    congr 3 <;> ring

/-- Reflection of a pair. -/
def frefl (x : FS) : FS := (-(x.1 + x.2.length - 1), x.2.reverse)

theorem val_frefl (x : FS) : val (frefl x) = R (val x) := by
  unfold frefl val
  rw [toL_eq_toR, toL_eq_toR, R_toR, castL_reverse, castL_length]

/-! ### Norms -/

theorem norm_toR_le (o : ℤ) (l : List ℝ) : ‖toR o l‖ ≤ (l.map fun x => |x|).sum := by
  induction l generalizing o with
  | nil => simp [toR_nil]
  | cons x l ih =>
    rw [toR_cons, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]

/-- The `ℓ¹` norm of an integer list, as a natural number. -/
def lnorm : List ℤ → ℕ
  | [] => 0
  | a :: c => a.natAbs + lnorm c

theorem norm_toL_le (o : ℤ) (l : List ℤ) : ‖toL o l‖ ≤ (lnorm l : ℝ) := by
  induction l generalizing o with
  | nil => simp [lnorm, toL_nil]
  | cons a l ih =>
    rw [toL_cons, lnorm, Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

theorem norm_val_le (x : FS) : ‖val x‖ ≤ (lnorm x.2 : ℝ) := norm_toL_le x.1 x.2

/-! ### The sign multiplier `σ` and the index multiplier -/

/-- `σ k = sign (sin (k π / 3))`. -/
def sig (k : ℤ) : ℤ :=
  match k % 6 with
  | 1 => 1
  | 2 => 1
  | 4 => -1
  | 5 => -1
  | _ => 0

theorem sig_abs_le (k : ℤ) : |((sig k : ℤ) : ℝ)| ≤ 1 := by
  unfold sig
  split <;> norm_num

/-- `σ` as a bounded multiplier on `L`. -/
noncomputable def sigL : L →L[ℝ] L := dm (fun k => (sig k : ℝ)) sig_abs_le

/-- Multiply each entry by `σ` of its index. -/
def lsig : ℤ → List ℤ → List ℤ
  | _, [] => []
  | o, a :: c => (sig o * a) :: lsig (o + 1) c

theorem sigL_toL : ∀ (o : ℤ) (l : List ℤ), sigL (toL o l) = toL o (lsig o l) := by
  intro o l
  induction l generalizing o with
  | nil => simp [toL_nil, lsig]
  | cons a l ih =>
    rw [toL_cons, map_add, map_smul, ih, lsig, toL_cons]
    unfold sigL
    rw [dm_e, smul_smul]
    push_cast
    ring_nf

def fsig (x : FS) : FS := (x.1, lsig x.1 x.2)

theorem val_fsig (x : FS) : sigL (val x) = val (fsig x) := sigL_toL x.1 x.2

/-- Multiply each entry by its index. -/
def lkmul : ℤ → List ℤ → List ℤ
  | _, [] => []
  | o, a :: c => (o * a) :: lkmul (o + 1) c

def fkmul (x : FS) : FS := (x.1, lkmul x.1 x.2)

end FigureEight
