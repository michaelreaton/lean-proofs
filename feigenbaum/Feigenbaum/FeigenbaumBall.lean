import Feigenbaum.FeigenbaumOperator

/-!
# Rational ball arithmetic in the coefficient algebra

Computable polynomial arithmetic on `List ℚ` and its meaning in `X`. A ball `(c, e)` stands for
all `x : X` with `‖x - ev c‖ ≤ e`. Every operation rounds and truncates its centre and measures
the exact `ℓ¹` distance to the unrounded result, so no rounding lemma is needed: soundness is
`mem_bAdd`, `mem_bSmul`, `mem_bMul`, `mem_bRound`, `mem_bHorner`.
-/

namespace Feigenbaum

/-! ### Polynomials as coefficient lists -/

def padd : List ℚ → List ℚ → List ℚ
  | [], d => d
  | a :: c, [] => a :: c
  | a :: c, b :: d => (a + b) :: padd c d

def psmul (q : ℚ) (c : List ℚ) : List ℚ := c.map (q * ·)

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: c, d => padd (psmul a d) (0 :: pmul c d)

def norm1 (c : List ℚ) : ℚ := (c.map (|·|)).sum

/-- The element of `X` with the given finitely many coefficients. -/
noncomputable def ev : List ℚ → X
  | [] => 0
  | a :: c => (a : ℝ) • (1 : X) + w * ev c

theorem ev_padd (c d : List ℚ) : ev (padd c d) = ev c + ev d := by
  induction c generalizing d with
  | nil => simp [padd, ev]
  | cons a c ih =>
    cases d with
    | nil => simp [padd, ev]
    | cons b d =>
      simp only [padd, ev, ih, Rat.cast_add, add_smul, mul_add]
      abel

theorem ev_psmul (q : ℚ) (c : List ℚ) : ev (psmul q c) = (q : ℝ) • ev c := by
  induction c with
  | nil => simp [psmul, ev]
  | cons a c ih =>
    have ih' : ev (List.map (fun x => q * x) c) = (q : ℝ) • ev c := ih
    simp only [psmul, List.map_cons, ev, ih', Rat.cast_mul, smul_add, mul_smul_comm, smul_smul]

theorem ev_pmul (c d : List ℚ) : ev (pmul c d) = ev c * ev d := by
  induction c with
  | nil => simp [pmul, ev]
  | cons a c ih =>
    rw [pmul, ev_padd, ev_psmul, ev, ih, ev, Rat.cast_zero, zero_smul, zero_add, add_mul,
      smul_mul_assoc, one_mul, mul_assoc]

theorem norm1_nonneg (c : List ℚ) : 0 ≤ norm1 c := by
  unfold norm1
  exact List.sum_nonneg fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg y

theorem norm1_cons (a : ℚ) (c : List ℚ) : norm1 (a :: c) = |a| + norm1 c := by
  simp [norm1]

theorem norm_ev_le (c : List ℚ) : ‖ev c‖ ≤ ((norm1 c : ℚ) : ℝ) := by
  induction c with
  | nil => simp [ev, norm1]
  | cons a c ih =>
    rw [ev, norm1_cons]
    push_cast
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_w, one_mul]
      exact ih

theorem ev_apply (c : List ℚ) (n : ℕ) : (ev c) n = ((c.getD n 0 : ℚ) : ℝ) := by
  induction c generalizing n with
  | nil => simp [ev]
  | cons a c ih =>
    cases n with
    | zero =>
      have h : ((a : ℝ) • (1 : X) + w * ev c) 0 = (a : ℝ) * (1 : X) 0 + (w * ev c) 0 := by
        rw [show ((a : ℝ) • (1 : X) + w * ev c) 0 = ((a : ℝ) • (1 : X)) 0 + (w * ev c) 0 from rfl,
          smul_apply]
      rw [ev, h, one_apply, w_mul_apply_zero]
      simp
    | succ n =>
      have h : ((a : ℝ) • (1 : X) + w * ev c) (n + 1)
          = (a : ℝ) * (1 : X) (n + 1) + (w * ev c) (n + 1) := by
        rw [show ((a : ℝ) • (1 : X) + w * ev c) (n + 1)
          = ((a : ℝ) • (1 : X)) (n + 1) + (w * ev c) (n + 1) from rfl, smul_apply]
      rw [ev, h, one_apply, w_mul_apply_succ, ih]
      simp

/-- Horner evaluation of a coefficient list at an element of `X`. -/
noncomputable def hornerX (cs : List ℚ) (x : X) : X :=
  cs.foldr (fun c acc => (c : ℝ) • (1 : X) + x * acc) 0

theorem sub_ev {x : X} (hx : ‖x‖ ≤ 1) (cs : List ℚ) : sub (ev cs) x = hornerX cs x := by
  induction cs with
  | nil =>
    have h := sub_smul hx 0 (0 : X)
    simpa [ev, hornerX] using h
  | cons a c ih =>
    have e : hornerX (a :: c) x = (a : ℝ) • (1 : X) + x * hornerX c x := rfl
    rw [ev, sub_add hx, sub_smul hx, sub_one, sub_w_mul hx, ih, e]

/-! ### The derivative list -/

def pderivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | i, c :: cs => ((i : ℚ) * c) :: pderivAux (i + 1) cs

def pderiv (cs : List ℚ) : List ℚ := pderivAux 1 cs.tail

theorem pderivAux_getD (i : ℕ) (l : List ℚ) (k : ℕ) :
    (pderivAux i l).getD k 0 = ((i + k : ℕ) : ℚ) * l.getD k 0 := by
  induction l generalizing i k with
  | nil => simp [pderivAux]
  | cons c cs ih =>
    cases k with
    | zero => simp [pderivAux]
    | succ k =>
      simp only [pderivAux, List.getD_cons_succ, ih]
      congr 2
      omega

theorem pderiv_getD (cs : List ℚ) (k : ℕ) :
    (pderiv cs).getD k 0 = ((k + 1 : ℕ) : ℚ) * cs.getD (k + 1) 0 := by
  unfold pderiv
  rw [pderivAux_getD]
  cases cs with
  | nil => simp
  | cons c cs =>
    simp only [List.tail_cons, List.getD_cons_succ]
    congr 2
    omega

theorem dsub_ev {ρ : ℝ} {x : X} (h1 : ρ < 1) (hx : ‖x‖ ≤ ρ) (cs : List ℚ) :
    dsub (ev cs) x = hornerX (pderiv cs) x := by
  rw [← sub_ev (hx.trans h1.le)]
  refine HasSum.unique (dsub_hasSum h1 hx (ev cs)) ?_
  refine (sub_hasSum (hx.trans h1.le) (ev (pderiv cs))).congr_fun fun k => ?_
  rw [ev_apply, ev_apply, pderiv_getD]
  push_cast
  have hk : ((k : X) + 1) * x ^ k = ((k : ℝ) + 1) • x ^ k := by
    rw [add_mul, add_smul, one_mul, one_smul, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul ℝ]
  rw [hk, smul_smul, mul_comm]

/-! ### Balls -/

abbrev Ball := List ℚ × ℚ

/-- `x` lies in the ball `b`. -/
def Mem (b : Ball) (x : X) : Prop := ‖x - ev b.1‖ ≤ ((b.2 : ℚ) : ℝ)

def up (P : ℕ) (q : ℚ) : ℚ := (⌈q * 2 ^ P⌉ : ℤ) / 2 ^ P

def rdq (P : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ P⌋ : ℤ) / 2 ^ P

theorem le_up (P : ℕ) (q : ℚ) : q ≤ up P q := by
  unfold up
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- Round and truncate a centre; the second component is the exact `ℓ¹` distance. -/
def approxC (P N : ℕ) (c : List ℚ) : List ℚ × ℚ :=
  (((c.take (N + 1)).map (rdq P)),
    norm1 (padd c (psmul (-1) ((c.take (N + 1)).map (rdq P)))))

theorem approxC_sound (P N : ℕ) (c : List ℚ) :
    ‖ev c - ev (approxC P N c).1‖ ≤ (((approxC P N c).2 : ℚ) : ℝ) := by
  have h := norm_ev_le (padd c (psmul (-1) ((c.take (N + 1)).map (rdq P))))
  rw [ev_padd, ev_psmul] at h
  have e : ev c - ev (approxC P N c).1
      = ev c + ((-1 : ℚ) : ℝ) • ev ((c.take (N + 1)).map (rdq P)) := by
    simp [approxC, sub_eq_add_neg]
  rw [e]
  exact h

def bConst (c : List ℚ) : Ball := (c, 0)

def bAdd (b1 b2 : Ball) : Ball := (padd b1.1 b2.1, b1.2 + b2.2)

def bSmul (q : ℚ) (b : Ball) : Ball := (psmul q b.1, |q| * b.2)

def bMul (P N : ℕ) (b1 b2 : Ball) : Ball :=
  ((approxC P N (pmul b1.1 b2.1)).1,
    up P ((approxC P N (pmul b1.1 b2.1)).2
      + norm1 b1.1 * b2.2 + norm1 b2.1 * b1.2 + b1.2 * b2.2))

def bRound (P N : ℕ) (b : Ball) : Ball :=
  ((approxC P N b.1).1, up P ((approxC P N b.1).2 + b.2))

def bHorner (P N : ℕ) (cs : List ℚ) (v : Ball) : Ball :=
  cs.foldr (fun c acc => bAdd (bConst [c]) (bMul P N v acc)) (bConst [])

def bNorm (b : Ball) : ℚ := norm1 b.1 + b.2

theorem mem_bConst (c : List ℚ) : Mem (bConst c) (ev c) := by
  simp [Mem, bConst]

theorem Mem.err_nonneg {b : Ball} {x : X} (h : Mem b x) : (0 : ℝ) ≤ ((b.2 : ℚ) : ℝ) :=
  (norm_nonneg _).trans h

theorem mem_bAdd {b1 b2 : Ball} {x1 x2 : X} (h1 : Mem b1 x1) (h2 : Mem b2 x2) :
    Mem (bAdd b1 b2) (x1 + x2) := by
  unfold Mem bAdd at *
  simp only [ev_padd, Rat.cast_add]
  have e : x1 + x2 - (ev b1.1 + ev b2.1) = (x1 - ev b1.1) + (x2 - ev b2.1) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem mem_bSmul (q : ℚ) {b : Ball} {x : X} (h : Mem b x) : Mem (bSmul q b) ((q : ℝ) • x) := by
  unfold Mem bSmul at *
  simp only [ev_psmul, Rat.cast_mul, Rat.cast_abs]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem mem_bMul (P N : ℕ) {b1 b2 : Ball} {x1 x2 : X} (h1 : Mem b1 x1) (h2 : Mem b2 x2) :
    Mem (bMul P N b1 b2) (x1 * x2) := by
  have hup := le_up P ((approxC P N (pmul b1.1 b2.1)).2
      + norm1 b1.1 * b2.2 + norm1 b2.1 * b1.2 + b1.2 * b2.2)
  have hup' : ((((approxC P N (pmul b1.1 b2.1)).2
      + norm1 b1.1 * b2.2 + norm1 b2.1 * b1.2 + b1.2 * b2.2 : ℚ)) : ℝ)
      ≤ (((bMul P N b1 b2).2 : ℚ) : ℝ) := by
    exact_mod_cast hup
  refine le_trans ?_ hup'
  have ha := approxC_sound P N (pmul b1.1 b2.1)
  rw [ev_pmul] at ha
  have n1 := norm_ev_le b1.1
  have n2 := norm_ev_le b2.1
  have e1 := h1.err_nonneg
  have e2 := h2.err_nonneg
  unfold Mem at h1 h2
  have e : x1 * x2 - ev (bMul P N b1 b2).1
      = (x1 - ev b1.1) * ev b2.1 + ev b1.1 * (x2 - ev b2.1) + (x1 - ev b1.1) * (x2 - ev b2.1)
        + (ev b1.1 * ev b2.1 - ev (approxC P N (pmul b1.1 b2.1)).1) := by
    simp only [bMul]; ring
  rw [e]
  push_cast
  have t1 : ‖(x1 - ev b1.1) * ev b2.1‖ ≤ ((norm1 b2.1 : ℚ) : ℝ) * ((b1.2 : ℚ) : ℝ) := by
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul n2 h1 (norm_nonneg _) (by exact_mod_cast norm1_nonneg _)
  have t2 : ‖ev b1.1 * (x2 - ev b2.1)‖ ≤ ((norm1 b1.1 : ℚ) : ℝ) * ((b2.2 : ℚ) : ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul n1 h2 (norm_nonneg _) (by exact_mod_cast norm1_nonneg _))
  have t3 : ‖(x1 - ev b1.1) * (x2 - ev b2.1)‖ ≤ ((b1.2 : ℚ) : ℝ) * ((b2.2 : ℚ) : ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) e1)
  have hsum := norm_add₄_le (a := (x1 - ev b1.1) * ev b2.1) (b := ev b1.1 * (x2 - ev b2.1))
    (c := (x1 - ev b1.1) * (x2 - ev b2.1))
    (d := ev b1.1 * ev b2.1 - ev (approxC P N (pmul b1.1 b2.1)).1)
  linarith

theorem mem_bRound (P N : ℕ) {b : Ball} {x : X} (h : Mem b x) : Mem (bRound P N b) x := by
  have hup := le_up P ((approxC P N b.1).2 + b.2)
  have hup' : ((((approxC P N b.1).2 + b.2 : ℚ)) : ℝ) ≤ (((bRound P N b).2 : ℚ) : ℝ) := by
    exact_mod_cast hup
  refine le_trans ?_ hup'
  have ha := approxC_sound P N b.1
  unfold Mem at h
  have e : x - ev (bRound P N b).1 = (x - ev b.1) + (ev b.1 - ev (approxC P N b.1).1) := by
    simp only [bRound]; abel
  rw [e]
  push_cast
  have := norm_add_le (x - ev b.1) (ev b.1 - ev (approxC P N b.1).1)
  linarith

theorem mem_bHorner (P N : ℕ) (cs : List ℚ) {v : Ball} {x : X} (h : Mem v x) :
    Mem (bHorner P N cs v) (hornerX cs x) := by
  induction cs with
  | nil => simpa [bHorner, hornerX, ev] using mem_bConst []
  | cons c cs ih =>
    have e1 : bHorner P N (c :: cs) v = bAdd (bConst [c]) (bMul P N v (bHorner P N cs v)) := rfl
    have e2 : hornerX (c :: cs) x = (c : ℝ) • (1 : X) + x * hornerX cs x := rfl
    rw [e1, e2]
    have hc : Mem (bConst [c]) ((c : ℝ) • (1 : X)) := by
      have := mem_bConst [c]
      simpa [ev] using this
    exact mem_bAdd hc (mem_bMul P N h ih)

theorem Mem.norm_le {b : Ball} {x : X} (h : Mem b x) : ‖x‖ ≤ ((bNorm b : ℚ) : ℝ) := by
  unfold Mem at h
  unfold bNorm
  push_cast
  have h1 := norm_le_insert' x (ev b.1)
  have h2 := norm_ev_le b.1
  linarith

theorem Mem.sub_norm_le {b : Ball} {x : X} (h : Mem b x) (c : List ℚ) :
    ‖x - ev c‖ ≤ ((bNorm (bAdd b (bConst (psmul (-1) c))) : ℚ) : ℝ) := by
  have h2 : Mem (bAdd b (bConst (psmul (-1) c))) (x + ev (psmul (-1) c)) :=
    mem_bAdd h (mem_bConst _)
  have e : x - ev c = x + ev (psmul (-1) c) := by
    rw [ev_psmul]; simp [sub_eq_add_neg]
  rw [e]
  exact h2.norm_le

end Feigenbaum
