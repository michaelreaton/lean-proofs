import Feigenbaum.FeigenbaumFixedPoint
import Feigenbaum.FeigenbaumBall

/-!
# Soundness of the finite certificate

Everything here is generic in the data (a list of rationals `fbL` for the approximate fixed
point, a list of columns `cols` for the approximate inverse, and rational balls for the
intermediate quantities).  `fixed_point_of_cert` turns finitely many decidable rational checks
into a fixed point of `T`; `range_bounds` controls the values of the function on `[-1,1]`.
-/

namespace Feigenbaum

theorem castLe {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h

theorem castLt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr h

theorem e_apply_self (k : ℕ) : e k k = 1 := by simp [e_apply]

theorem e_apply_ne {j k : ℕ} (h : j ≠ k) : e k j = 0 := by simp [e_apply, h]

theorem one_apply_zero : (1 : X) 0 = 1 := by simp [one_apply]

/-! ### Coefficient functionals, unit vectors, linear combinations -/

/-- The `j`-th coefficient as a bounded functional. -/
noncomputable def coefL (j : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => a j
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
    1 (fun a => by rw [one_mul]; exact abs_apply_le a j)

theorem coefL_apply (j : ℕ) (a : X) : coefL j a = a j := rfl

/-- Coefficient list of the basis vector `e k`. -/
def unitL (k : ℕ) : List ℚ := List.replicate k 0 ++ [1]

theorem ev_unitL (k : ℕ) : ev (unitL k) = e k := by
  induction k with
  | zero => simp [unitL, ev, e_zero]
  | succ k ih =>
    have h : unitL (k + 1) = 0 :: unitL k := by simp [unitL, List.replicate_succ]
    rw [h, ev, ih, e_eq_pow, e_eq_pow, pow_succ']
    simp

/-- `∑ i, c i • e (k + i)`. -/
noncomputable def evFrom : ℕ → List ℚ → X
  | _, [] => 0
  | k, a :: c => (a : ℝ) • e k + evFrom (k + 1) c

theorem evFrom_eq (c : List ℚ) : ∀ k : ℕ, evFrom k c = w ^ k * ev c := by
  induction c with
  | nil => intro k; simp [evFrom, ev]
  | cons a c ih =>
    intro k
    rw [evFrom, ih, ev, e_eq_pow, pow_succ, mul_add, mul_smul_comm, mul_one, mul_assoc]

/-- Ball for a linear combination of the vectors enclosed by `bs`. -/
def bComb : List ℚ → List Ball → Ball
  | a :: c, b :: bs => bAdd (bSmul a b) (bComb c bs)
  | _, _ => bConst []

/-- The balls `bs` enclose `F k, F (k+1), …`. -/
def AllMem (F : ℕ → X) : ℕ → List Ball → Prop
  | _, [] => True
  | k, b :: bs => Mem b (F k) ∧ AllMem F (k + 1) bs

theorem mem_bComb (M : X →L[ℝ] X) (c : List ℚ) :
    ∀ (bs : List Ball) (k : ℕ), c.length ≤ bs.length →
      AllMem (fun i => M (e i)) k bs → Mem (bComb c bs) (M (evFrom k c)) := by
  induction c with
  | nil =>
    intro bs k _ _
    have h : bComb [] bs = bConst [] := by cases bs <;> rfl
    rw [h]
    simpa [evFrom, ev] using mem_bConst []
  | cons a c ih =>
    intro bs k hlen h
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have h' : Mem b (M (e k)) ∧ AllMem (fun i => M (e i)) (k + 1) bs := h
      have e1 : bComb (a :: c) (b :: bs) = bAdd (bSmul a b) (bComb c bs) := rfl
      rw [e1, evFrom, map_add, map_smul]
      exact mem_bAdd (mem_bSmul a h'.1) (ih bs (k + 1) (by simpa using hlen) h'.2)

/-! ### The approximate inverse -/

/-- `A u = -u + ∑_{j < n} u_j • (col_j + e_j)`: the matrix `cols` on the first `n` coordinates
and `-1` on the rest. -/
noncomputable def AL (cols : List (List ℚ)) : X →L[ℝ] X :=
  -ContinuousLinearMap.id ℝ X
    + ∑ j ∈ Finset.range cols.length, (coefL j).smulRight (ev (cols.getD j []) + e j)

theorem AL_apply (cols : List (List ℚ)) (u : X) :
    AL cols u = -u + ∑ j ∈ Finset.range cols.length, u j • (ev (cols.getD j []) + e j) := by
  simp [AL, coefL_apply]

theorem AL_e_lt {cols : List (List ℚ)} {k : ℕ} (h : k < cols.length) :
    AL cols (e k) = ev (cols.getD k []) := by
  rw [AL_apply, Finset.sum_eq_single k]
  · rw [e_apply_self, one_smul]; abel
  · intro j _ hj; rw [e_apply_ne hj, zero_smul]
  · intro hk; exact absurd (Finset.mem_range.mpr h) hk

theorem AL_e_ge {cols : List (List ℚ)} {k : ℕ} (h : cols.length ≤ k) :
    AL cols (e k) = -e k := by
  rw [AL_apply, Finset.sum_eq_zero, add_zero]
  intro j hj
  have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
  rw [e_apply_ne hjk, zero_smul]

theorem norm_AL_le (cols : List (List ℚ)) (a0 : ℚ) (h1 : 1 ≤ a0)
    (hc : ∀ i < cols.length, norm1 (cols.getD i []) ≤ a0) (u : X) :
    ‖AL cols u‖ ≤ (a0 : ℝ) * ‖u‖ := by
  refine opNorm_le_of_basis (AL cols) a0 (fun k => ?_) u
  by_cases hk : k < cols.length
  · rw [AL_e_lt hk]
    exact (norm_ev_le _).trans (by exact_mod_cast hc k hk)
  · rw [AL_e_ge (not_lt.mp hk), norm_neg, norm_e]
    exact_mod_cast h1

/-! ### The data of the base point -/

/-- `λ` of a coefficient list. -/
def lbQ (c : List ℚ) : ℚ := -c.getD 0 0

theorem lam_ev (c : List ℚ) : lam (ev c) = ((lbQ c : ℚ) : ℝ) := by
  simp [lam, lbQ, c0_apply, ev_apply]

/-- Coefficient list of `sig l`. -/
def sigL (l : ℚ) : List ℚ := [2 / 5 * (l ^ 2 - 1), l ^ 2]

theorem ev_sigL (l : ℚ) : ev (sigL l) = sig (l : ℝ) := by
  unfold sigL sig c1
  simp only [ev]
  push_cast
  rw [mul_zero, add_zero, mul_smul_comm, mul_one]
  module

theorem mem_one : Mem (bConst [1]) (1 : X) := by
  simpa [ev] using mem_bConst [1]

theorem mem_q (P N : ℕ) {pB : Ball} {p : X} (hp : Mem pB p) :
    Mem (bSmul (2 / 5) (bAdd (bMul P N pB pB) (bConst [-1]))) ((2 / 5 : ℝ) • (p ^ 2 - 1)) := by
  have h1 : Mem (bConst [-1]) (-1 : X) := by
    simpa [ev] using mem_bConst [-1]
  have h2 := mem_bSmul (2 / 5) (mem_bAdd (mem_bMul P N hp hp) h1)
  have e1 : (((2 / 5 : ℚ)) : ℝ) = 2 / 5 := by norm_num
  rw [e1] at h2
  rw [pow_two, sub_eq_add_neg]
  exact h2

/-! ### The linear part on the basis -/

theorem lam_e_succ (k : ℕ) : lam (e (k + 1)) = 0 := by
  unfold lam
  rw [c0_apply, e_apply_ne (Nat.succ_ne_zero k).symm, neg_zero]

theorem lam_one : lam (1 : X) = -1 := by
  unfold lam
  rw [c0_apply, one_apply_zero]

theorem Lfun_e_succ (fb : X) (k : ℕ) :
    Lfun fb (e (k + 1)) = (-(lam fb)⁻¹) • (qOf fb ^ (k + 1)
      + dsub fb (qOf fb) * ((4 / 5 : ℝ) • pOf fb) * sig (lam fb) ^ (k + 1)) := by
  unfold Lfun Cfun Qfun Pfun Vfun
  rw [lam_e_succ, sub_e, sub_e]
  simp only [zero_mul, mul_zero, zero_smul, add_zero, zero_sub]
  rw [neg_smul]
  simp only [Algebra.smul_def]
  ring

theorem Lfun_one (fb : X) :
    Lfun fb 1 = (-((lam fb)⁻¹ ^ 2)) • cOf fb + (-(lam fb)⁻¹) • ((1 : X) + dsub fb (qOf fb)
        * ((4 / 5 : ℝ) • (pOf fb * (1 + dsub fb (sig (lam fb)) * ((-2 * lam fb) • c1))))) := by
  unfold Lfun Cfun Qfun Pfun Vfun
  rw [lam_one, sub_one, sub_one]
  have e2 : (2 * lam fb * (-1) : ℝ) = -2 * lam fb := by ring
  rw [e2]
  module

/-- Ball for `L e_0`. -/
def le0 (P N : ℕ) (l : ℚ) (pB cB GsB GqB : Ball) : Ball :=
  bRound P N (bAdd (bSmul (-(1 / l ^ 2)) cB) (bSmul (-(1 / l))
    (bAdd (bConst [1]) (bMul P N GqB (bSmul (4 / 5)
      (bMul P N pB (bAdd (bConst [1]) (bMul P N GsB (bConst (psmul (-2 * l) [2 / 5, 1]))))))))))

theorem mem_le0 (P N : ℕ) {fb : X} {l : ℚ} (hl : lam fb = (l : ℝ)) {pB cB GsB GqB : Ball}
    (hp : Mem pB (pOf fb)) (hc : Mem cB (cOf fb)) (hGs : Mem GsB (dsub fb (sig (lam fb))))
    (hGq : Mem GqB (dsub fb (qOf fb))) : Mem (le0 P N l pB cB GsB GqB) (Lfun fb (e 0)) := by
  have hc1 : Mem (bConst (psmul (-2 * l) [2 / 5, 1])) ((-2 * lam fb) • c1) := by
    have h := mem_bConst (psmul (-2 * l) [2 / 5, 1])
    rw [ev_psmul] at h
    have e1 : ev [2 / 5, 1] = c1 := by
      unfold c1
      simp only [ev]
      push_cast
      rw [mul_zero, add_zero, one_smul, mul_one]
    rw [e1] at h
    rw [hl]
    push_cast at h
    exact h
  have a1 : ((-(1 / l ^ 2) : ℚ) : ℝ) = -((lam fb)⁻¹ ^ 2) := by rw [hl]; push_cast; ring
  have a2 : ((-(1 / l) : ℚ) : ℝ) = -(lam fb)⁻¹ := by rw [hl]; push_cast; ring
  have a3 : (((4 / 5 : ℚ)) : ℝ) = 4 / 5 := by norm_num
  have h := mem_bRound P N (mem_bAdd (mem_bSmul (-(1 / l ^ 2)) hc) (mem_bSmul (-(1 / l))
    (mem_bAdd mem_one (mem_bMul P N hGq (mem_bSmul (4 / 5)
      (mem_bMul P N hp (mem_bAdd mem_one (mem_bMul P N hGs hc1))))))))
  rw [a1, a2, a3] at h
  rw [e_zero, Lfun_one]
  exact h

/-- Balls for `L e_{j+1}, L e_{j+2}, …` from running powers of `sig` and `q`. -/
def leTail (P N : ℕ) (l : ℚ) (sb qB UB : Ball) : ℕ → Ball → Ball → List Ball
  | 0, _, _ => []
  | n + 1, sp, qp =>
    bRound P N (bSmul (-(1 / l)) (bAdd (bMul P N qp qB) (bMul P N UB (bMul P N sp sb))))
      :: leTail P N l sb qB UB n (bMul P N sp sb) (bMul P N qp qB)

theorem allMem_leTail (P N : ℕ) {fb : X} {l : ℚ} (hl : lam fb = (l : ℝ)) {sb qB UB : Ball}
    (hs : Mem sb (sig (lam fb))) (hq : Mem qB (qOf fb))
    (hU : Mem UB (dsub fb (qOf fb) * ((4 / 5 : ℝ) • pOf fb))) :
    ∀ (n j : ℕ) (sp qp : Ball), Mem sp (sig (lam fb) ^ j) → Mem qp (qOf fb ^ j) →
      AllMem (fun i => Lfun fb (e i)) (j + 1) (leTail P N l sb qB UB n sp qp) := by
  intro n
  induction n with
  | zero => intro j sp qp _ _; exact trivial
  | succ n ih =>
    intro j sp qp hsp hqp
    have hsp' : Mem (bMul P N sp sb) (sig (lam fb) ^ (j + 1)) := by
      rw [pow_succ]; exact mem_bMul P N hsp hs
    have hqp' : Mem (bMul P N qp qB) (qOf fb ^ (j + 1)) := by
      rw [pow_succ]; exact mem_bMul P N hqp hq
    have a2 : ((-(1 / l) : ℚ) : ℝ) = -(lam fb)⁻¹ := by rw [hl]; push_cast; ring
    have h := mem_bRound P N (mem_bSmul (-(1 / l)) (mem_bAdd hqp' (mem_bMul P N hU hsp')))
    rw [a2, ← Lfun_e_succ] at h
    exact ⟨h, ih (j + 1) _ _ hsp' hqp'⟩

theorem norm_Lfun_tail {fb : X} {r : ℝ} (h : Hyp fb r) {qn Un : ℝ} (hqn : ‖qOf fb‖ ≤ qn)
    (hqn1 : qn ≤ 1) (hUn : ‖dsub fb (qOf fb) * ((4 / 5 : ℝ) • pOf fb)‖ ≤ Un) {n k : ℕ}
    (hn : 1 ≤ n) (hk : n ≤ k) :
    ‖Lfun fb (e k)‖ ≤ (lam fb)⁻¹ * (qn ^ n + Un * (1 / 2) ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hlpos : 0 < lam fb := by linarith [h.lam_lo h.self_mem]
  have hs := h.norm_sig h.self_mem
  rw [Lfun_e_succ, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlpos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlpos).le
  have hq0 : 0 ≤ qn := (norm_nonneg _).trans hqn
  have h1 : ‖qOf fb ^ (k + 1)‖ ≤ qn ^ n :=
    (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hqn _).trans
      (pow_le_pow_of_le_one hq0 hqn1 hk))
  have h2 : ‖sig (lam fb) ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ n :=
    (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hs _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have h3 : ‖dsub fb (qOf fb) * ((4 / 5 : ℝ) • pOf fb) * sig (lam fb) ^ (k + 1)‖
      ≤ Un * (1 / 2 : ℝ) ^ n :=
    (norm_mul_le _ _).trans (mul_le_mul hUn h2 (norm_nonneg _) ((norm_nonneg _).trans hUn))
  exact (norm_add_le _ _).trans (add_le_add h1 h3)

/-- Ball for the `k`-th column of `1 - (L - 1) A`. -/
def colBall (LE : List Ball) (k : ℕ) (col : List ℚ) : Ball :=
  bAdd (bConst (unitL k)) (bSmul (-1) (bAdd (bComb col LE) (bConst (psmul (-1) col))))

theorem norm_col_le (M : X →L[ℝ] X) (LE : List Ball) (hLE : AllMem (fun i => M (e i)) 0 LE)
    (k : ℕ) (col : List ℚ) (hlen : col.length ≤ LE.length) :
    ‖e k - (M (ev col) - ev col)‖ ≤ ((bNorm (colBall LE k col) : ℚ) : ℝ) := by
  have h1 : Mem (bComb col LE) (M (ev col)) := by
    have h := mem_bComb M col LE 0 hlen hLE
    rwa [evFrom_eq, pow_zero, one_mul] at h
  have h2 := mem_bAdd (mem_bConst (unitL k))
    (mem_bSmul (-1) (mem_bAdd h1 (mem_bConst (psmul (-1) col))))
  rw [ev_unitL, ev_psmul] at h2
  have e1 : e k - (M (ev col) - ev col)
      = e k + ((-1 : ℚ) : ℝ) • (M (ev col) + ((-1 : ℚ) : ℝ) • ev col) := by
    push_cast; module
  rw [e1]
  exact h2.norm_le

/-- The enclosures of the intermediate quantities at the base point `ev fbL`. -/
theorem stage_facts (P N : ℕ) (fbL : List ℚ) (n : ℕ)
    (pB qB cB GsB GqB UB : Ball) (LE : List Ball) (r : ℚ)
    (hpB : bHorner P N fbL (bConst (sigL (lbQ fbL))) = pB)
    (hqB : bSmul (2 / 5) (bAdd (bMul P N pB pB) (bConst [-1])) = qB)
    (hcB : bHorner P N fbL qB = cB)
    (hGsB : bHorner P N (pderiv fbL) (bConst (sigL (lbQ fbL))) = GsB)
    (hGqB : bHorner P N (pderiv fbL) qB = GqB)
    (hUB : bMul P N GqB (bSmul (4 / 5) pB) = UB)
    (hLE : le0 P N (lbQ fbL) pB cB GsB GqB
      :: leTail P N (lbQ fbL) (bConst (sigL (lbQ fbL))) qB UB n
        (bConst [1]) (bConst [1]) = LE)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 10 ^ 6) (hF : norm1 fbL + r ≤ 5)
    (hl1 : 39 / 100 ≤ lbQ fbL - r) (hl2 : lbQ fbL + r ≤ 2 / 5)
    (hq : bNorm qB ≤ 694 / 1000) :
    Hyp (ev fbL) r ∧ Mem qB (qOf (ev fbL)) ∧ Mem cB (cOf (ev fbL)) ∧
      Mem UB (dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL))) ∧
      AllMem (fun i => Lfun (ev fbL) (e i)) 0 LE := by
  have hlam : lam (ev fbL) = ((lbQ fbL : ℚ) : ℝ) := lam_ev fbL
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hl1' : (39 / 100 : ℝ) ≤ lbQ fbL - r := by
    have h := castLe hl1; push_cast at h; exact h
  have hl2' : (lbQ fbL : ℝ) + r ≤ 2 / 5 := by
    have h := castLe hl2; push_cast at h; exact h
  have hsig : ‖sig (lam (ev fbL))‖ ≤ 1 / 2 :=
    norm_sig_le (by rw [hlam]; linarith) (by rw [hlam]; linarith)
  have hs1 : ‖sig (lam (ev fbL))‖ ≤ 1 := hsig.trans (by norm_num)
  have hsb : Mem (bConst (sigL (lbQ fbL))) (sig (lam (ev fbL))) := by
    rw [hlam, ← ev_sigL]; exact mem_bConst _
  have hp : Mem pB (pOf (ev fbL)) := by
    rw [← hpB]; unfold pOf; rw [sub_ev hs1]; exact mem_bHorner P N fbL hsb
  have hqm : Mem qB (qOf (ev fbL)) := by rw [← hqB]; exact mem_q P N hp
  have hq' : ((bNorm qB : ℚ) : ℝ) ≤ 694 / 1000 := by
    have h := castLe hq; push_cast at h; exact h
  have hqn : ‖qOf (ev fbL)‖ ≤ 694 / 1000 := hqm.norm_le.trans hq'
  have hr1' : (r : ℝ) ≤ 1 / 10 ^ 6 := by
    have h := castLe hr1; push_cast at h; exact h
  have hF' : ((norm1 fbL : ℚ) : ℝ) + r ≤ 5 := by
    have h := castLe hF; push_cast at h; exact h
  have hH : Hyp (ev fbL) r :=
    ⟨hr0', hr1', by have h := norm_ev_le fbL; linarith,
      by rw [hlam]; exact hl1', by rw [hlam]; exact hl2', hqn⟩
  have hq1 : ‖qOf (ev fbL)‖ ≤ 1 := hqn.trans (by norm_num)
  have hq7 : ‖qOf (ev fbL)‖ ≤ 7 / 10 := hqn.trans (by norm_num)
  have hc : Mem cB (cOf (ev fbL)) := by
    rw [← hcB]; unfold cOf; rw [sub_ev hq1]; exact mem_bHorner P N fbL hqm
  have hGs : Mem GsB (dsub (ev fbL) (sig (lam (ev fbL)))) := by
    rw [← hGsB, dsub_ev (by norm_num : (1 / 2 : ℝ) < 1) hsig]
    exact mem_bHorner P N _ hsb
  have hGq : Mem GqB (dsub (ev fbL) (qOf (ev fbL))) := by
    rw [← hGqB, dsub_ev (by norm_num : (7 / 10 : ℝ) < 1) hq7]
    exact mem_bHorner P N _ hqm
  have hU : Mem UB (dsub (ev fbL) (qOf (ev fbL)) * ((4 / 5 : ℝ) • pOf (ev fbL))) := by
    rw [← hUB]
    have h := mem_bMul P N hGq (mem_bSmul (4 / 5) hp)
    rwa [show (((4 / 5 : ℚ)) : ℝ) = 4 / 5 by norm_num] at h
  have hLEmem : AllMem (fun i => Lfun (ev fbL) (e i)) 0 LE := by
    rw [← hLE]
    refine ⟨mem_le0 P N hlam hp hc hGs hGq, ?_⟩
    exact allMem_leTail P N hlam hsb hqm hU _ 0 _ _ (by rw [pow_zero]; exact mem_one)
      (by rw [pow_zero]; exact mem_one)
  exact ⟨hH, hqm, hc, hU, hLEmem⟩

/-- Finitely many rational checks give a fixed point of `T` within `r` of `ev fbL`. -/
theorem fixed_point_of_cert (P N : ℕ) (fbL : List ℚ) (cols : List (List ℚ))
    (pB qB cB GsB GqB UB : Ball) (LE : List Ball) (r ρu a0 κ0 Y : ℚ)
    (hpB : bHorner P N fbL (bConst (sigL (lbQ fbL))) = pB)
    (hqB : bSmul (2 / 5) (bAdd (bMul P N pB pB) (bConst [-1])) = qB)
    (hcB : bHorner P N fbL qB = cB)
    (hGsB : bHorner P N (pderiv fbL) (bConst (sigL (lbQ fbL))) = GsB)
    (hGqB : bHorner P N (pderiv fbL) qB = GqB)
    (hUB : bMul P N GqB (bSmul (4 / 5) pB) = UB)
    (hLE : le0 P N (lbQ fbL) pB cB GsB GqB
      :: leTail P N (lbQ fbL) (bConst (sigL (lbQ fbL))) qB UB (cols.length - 1)
        (bConst [1]) (bConst [1]) = LE)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 10 ^ 6) (hF : norm1 fbL + r ≤ 5)
    (hl1 : 39 / 100 ≤ lbQ fbL - r) (hl2 : lbQ fbL + r ≤ 2 / 5)
    (hq : bNorm qB ≤ 694 / 1000)
    (hY : bNorm (bAdd (bSmul (-(1 / lbQ fbL)) cB) (bConst (psmul (-1) fbL))) ≤ Y)
    (hn : 1 ≤ cols.length)
    (hcols : ∀ i < cols.length, (cols.getD i []).length ≤ LE.length
      ∧ bNorm (colBall LE i (cols.getD i [])) ≤ κ0)
    (htail : 1 / lbQ fbL * (bNorm qB ^ cols.length + bNorm UB * (1 / 2) ^ cols.length) ≤ κ0)
    (hκ0 : 0 ≤ κ0) (ha1 : 1 ≤ a0) (ha : ∀ i < cols.length, norm1 (cols.getD i []) ≤ a0)
    (hρ : 0 ≤ ρu) (hrρ : a0 * ρu ≤ r)
    (hκ1 : κ0 + 10 ^ 6 * r * a0 < 1) (hball : Y + (κ0 + 10 ^ 6 * r * a0) * ρu ≤ ρu) :
    Hyp (ev fbL) r ∧ ∃ f : X, ‖f - ev fbL‖ ≤ (r : ℝ) ∧ T f = f := by
  obtain ⟨hH, hqm, hc, hU, hLEmem⟩ := stage_facts P N fbL (cols.length - 1) pB qB cB GsB GqB UB LE r
    hpB hqB hcB hGsB hGqB hUB hLE hr0 hr1 hF hl1 hl2 hq
  refine ⟨hH, ?_⟩
  have hlam : lam (ev fbL) = ((lbQ fbL : ℚ) : ℝ) := lam_ev fbL
  have hq' : ((bNorm qB : ℚ) : ℝ) ≤ 694 / 1000 := by
    have h := castLe hq; push_cast at h; exact h
  have hs1 : ‖sig (lam (ev fbL))‖ ≤ 1 := (hH.norm_sig hH.self_mem).trans (by norm_num)
  have hq1 : ‖qOf (ev fbL)‖ ≤ 1 := (hH.norm_qOf hH.self_mem).trans (by norm_num)
  have hLL : ∀ d, LL (ev fbL) hs1 hq1 d = Lfun (ev fbL) d := LL_apply _ hs1 hq1
  have hLEmem' : AllMem (fun i => LL (ev fbL) hs1 hq1 (e i)) 0 LE := by
    have e1 : (fun i => LL (ev fbL) hs1 hq1 (e i)) = fun i => Lfun (ev fbL) (e i) :=
      funext fun i => hLL _
    rw [e1]; exact hLEmem
  obtain ⟨M, hM⟩ : ∃ M : X →L[ℝ] X,
      ∀ u, M u = u - (Lfun (ev fbL) (AL cols u) - AL cols u) :=
    ⟨ContinuousLinearMap.id ℝ X - ((LL (ev fbL) hs1 hq1).comp (AL cols) - AL cols),
      fun u => by rw [← hLL]; rfl⟩
  have hqn1 : ((bNorm qB : ℚ) : ℝ) ≤ 1 := hq'.trans (by norm_num)
  have ht' : 1 / (lbQ fbL : ℝ) * ((bNorm qB : ℝ) ^ cols.length
      + (bNorm UB : ℝ) * (1 / 2) ^ cols.length) ≤ κ0 := by
    have h := castLe htail; push_cast at h; exact h
  have hκ : ∀ u : X, ‖u - (Lfun (ev fbL) (AL cols u) - AL cols u)‖ ≤ (κ0 : ℝ) * ‖u‖ := by
    intro u
    rw [← hM]
    refine opNorm_le_of_basis M κ0 (fun k => ?_) u
    rw [hM]
    by_cases hk : k < cols.length
    · rw [AL_e_lt hk, ← hLL]
      obtain ⟨hlen, hb⟩ := hcols k hk
      exact (norm_col_le _ LE hLEmem' k _ hlen).trans (by exact_mod_cast hb)
    · have hk' := not_lt.mp hk
      rw [AL_e_ge hk', ← hLL, map_neg, hLL]
      have e2 : e k - (-Lfun (ev fbL) (e k) - -e k) = Lfun (ev fbL) (e k) := by abel
      rw [e2]
      refine (norm_Lfun_tail hH hqm.norm_le hqn1 hU.norm_le hn hk').trans ?_
      rw [hlam, ← one_div]
      exact ht'
  have hYn : ‖T (ev fbL) - ev fbL‖ ≤ (Y : ℝ) := by
    have a2 : ((-(1 / lbQ fbL) : ℚ) : ℝ) = -(lam (ev fbL))⁻¹ := by rw [hlam]; push_cast; ring
    have hT : Mem (bSmul (-(1 / lbQ fbL)) cB) (T (ev fbL)) := by
      have h := mem_bSmul (-(1 / lbQ fbL)) hc
      rwa [a2] at h
    exact (hT.sub_norm_le fbL).trans (by exact_mod_cast hY)
  have ha0' : (0 : ℝ) ≤ a0 := by
    have h := castLe (zero_le_one.trans ha1); push_cast at h; exact h
  have hρ' : (0 : ℝ) ≤ ρu := by
    have h := castLe hρ; push_cast at h; exact h
  have hrρ' : (a0 : ℝ) * ρu ≤ r := by
    have h := castLe hrρ; push_cast at h; exact h
  have hκ0' : (0 : ℝ) ≤ κ0 := by
    have h := castLe hκ0; push_cast at h; exact h
  have hκ1' : (κ0 : ℝ) + 10 ^ 6 * r * a0 < 1 := by
    have h := castLt hκ1; push_cast at h; exact h
  have hball' : (Y : ℝ) + (κ0 + 10 ^ 6 * r * a0) * ρu ≤ ρu := by
    have h := castLe hball; push_cast at h; exact h
  exact exists_fixed_point hH (AL cols) (norm_AL_le cols a0 ha1 ha) ha0' hρ' hrρ'
    hκ hκ0' hYn hκ1' hball'

/-! ### Values of the function: `g` maps `[-1,1]` into itself -/

theorem c0_sub_smul_one {t : ℝ} (ht : |t| ≤ 1) (a : X) :
    c0 (sub a (t • (1 : X))) = evl t a := by
  have hv : ‖t • (1 : X)‖ ≤ 1 := by rw [norm_smul, norm_one, mul_one]; exact ht
  have h := (sub_hasSum hv a).mapL c0
  have h' : HasSum (fun k => a k * t ^ k) (c0 (sub a (t • (1 : X)))) := by
    refine h.congr_fun fun k => ?_
    rw [smul_pow, one_pow, c0_apply, smul_apply, smul_apply, one_apply_zero, mul_one]
  exact h'.tsum_eq.symm

theorem abs_evl_sub_evl_le {t s : ℝ} (ht : |t| ≤ 2 / 5) (hs : |s| ≤ 2 / 5) (a : X) :
    |evl t a - evl s a| ≤ ‖a‖ * (5 / 3 * |t - s|) := by
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  have hs1 : |s| ≤ 1 := hs.trans (by norm_num)
  have hv1 : ‖t • (1 : X)‖ ≤ 2 / 5 := by rw [norm_smul, norm_one, mul_one]; exact ht
  have hv2 : ‖s • (1 : X)‖ ≤ 2 / 5 := by rw [norm_smul, norm_one, mul_one]; exact hs
  have h := norm_sub_sub_le (by norm_num : (2 / 5 : ℝ) < 1) hv1 hv2 a
  rw [← c0_sub_smul_one ht1, ← c0_sub_smul_one hs1, ← map_sub]
  refine (abs_c0_le _).trans (h.trans ?_)
  have e1 : t • (1 : X) - s • (1 : X) = (t - s) • (1 : X) := by rw [_root_.sub_smul]
  rw [e1, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  norm_num

/-- Real evaluation of a coefficient list (Horner). -/
noncomputable def pev (c : List ℚ) (t : ℝ) : ℝ := c.foldr (fun a acc => (a : ℝ) + t * acc) 0

theorem pev_cons (a : ℚ) (c : List ℚ) (t : ℝ) : pev (a :: c) t = (a : ℝ) + t * pev c t := rfl

theorem evl_ev {t : ℝ} (ht : |t| ≤ 1) (c : List ℚ) : evl t (ev c) = pev c t := by
  induction c with
  | nil =>
    have h := evl_smul t 0 (0 : X)
    simpa [pev, ev] using h
  | cons a c ih =>
    rw [ev, evl_add ht, evl_smul, evl_one, evl_mul ht, evl_w, ih, pev_cons, mul_one]

/-- Rational evaluation of a coefficient list. -/
def pevQ (c : List ℚ) (t : ℚ) : ℚ := c.foldr (fun a acc => a + t * acc) 0

theorem pev_cast (c : List ℚ) (t : ℚ) : pev c (t : ℝ) = ((pevQ c t : ℚ) : ℝ) := by
  induction c with
  | nil => simp [pev, pevQ]
  | cons a c ih =>
    have e1 : pevQ (a :: c) t = a + t * pevQ c t := rfl
    rw [pev_cons, ih, e1]
    push_cast
    rfl

/-- Divided difference of a coefficient list. -/
noncomputable def pD (t s : ℝ) : List ℚ → ℝ
  | [] => 0
  | _ :: c => pev c t + s * pD t s c

theorem pev_sub (t s : ℝ) (c : List ℚ) : pev c t - pev c s = (t - s) * pD t s c := by
  induction c with
  | nil => simp [pev, pD]
  | cons a c ih =>
    have e3 : pD t s (a :: c) = pev c t + s * pD t s c := rfl
    rw [pev_cons, pev_cons, e3]
    linear_combination s * ih

/-- Weighted `ℓ¹` norm `∑ |c k| ρ^k`. -/
def nR (ρ : ℚ) (c : List ℚ) : ℚ := c.foldr (fun a acc => |a| + ρ * acc) 0

/-- Bound for the divided difference. -/
def dnR (ρ : ℚ) : List ℚ → ℚ
  | [] => 0
  | _ :: c => nR ρ c + ρ * dnR ρ c

theorem abs_pev_le {ρ : ℚ} {t : ℝ} (ht : |t| ≤ ρ) (c : List ℚ) :
    |pev c t| ≤ ((nR ρ c : ℚ) : ℝ) := by
  induction c with
  | nil => simp [pev, nR]
  | cons a c ih =>
    have e2 : nR ρ (a :: c) = |a| + ρ * nR ρ c := rfl
    rw [pev_cons, e2]
    push_cast
    have h1 := abs_add_le (a : ℝ) (t * pev c t)
    rw [abs_mul] at h1
    have h2 : |t| * |pev c t| ≤ (ρ : ℝ) * (nR ρ c : ℝ) :=
      mul_le_mul ht ih (abs_nonneg _) ((abs_nonneg _).trans ht)
    linarith

theorem abs_pD_le {ρ : ℚ} {t s : ℝ} (ht : |t| ≤ ρ) (hs : |s| ≤ ρ) (c : List ℚ) :
    |pD t s c| ≤ ((dnR ρ c : ℚ) : ℝ) := by
  induction c with
  | nil => simp [pD, dnR]
  | cons a c ih =>
    have e2 : dnR ρ (a :: c) = nR ρ c + ρ * dnR ρ c := rfl
    have e3 : pD t s (a :: c) = pev c t + s * pD t s c := rfl
    rw [e2, e3]
    push_cast
    have h1 := abs_add_le (pev c t) (s * pD t s c)
    rw [abs_mul] at h1
    have h2 : |s| * |pD t s c| ≤ (ρ : ℝ) * (dnR ρ c : ℝ) :=
      mul_le_mul hs ih (abs_nonneg _) ((abs_nonneg _).trans hs)
    have h3 := abs_pev_le ht c
    linarith

theorem abs_pD_sub_le {ρ : ℚ} {t s : ℝ} (ht : |t| ≤ ρ) (hs : |s| ≤ ρ) (c : List ℚ) :
    |pD t s c - ((c.getD 1 0 : ℚ) : ℝ)|
      ≤ ((ρ * nR ρ (c.drop 2) + ρ * dnR ρ (c.drop 1) : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ ρ := (abs_nonneg _).trans ht
  match c with
  | [] => simp [pD, nR, dnR]
  | [a] => simp [pD, pev, nR, dnR]
  | a :: b :: c' =>
    have hg : (a :: b :: c').getD 1 0 = b := rfl
    have e1 : pD t s (a :: b :: c') = ((b : ℝ) + t * pev c' t) + s * pD t s (b :: c') := rfl
    have e2 : pD t s (a :: b :: c') - (((a :: b :: c').getD 1 0 : ℚ) : ℝ)
        = t * pev c' t + s * pD t s (b :: c') := by
      rw [e1, hg]; ring
    rw [e2]
    change _ ≤ ((ρ * nR ρ c' + ρ * dnR ρ (b :: c') : ℚ) : ℝ)
    push_cast
    have h1 := abs_pev_le ht c'
    have h2 := abs_pD_le ht hs (b :: c')
    have h3 : |t| * |pev c' t| ≤ (ρ : ℝ) * (nR ρ c' : ℝ) :=
      mul_le_mul ht h1 (abs_nonneg _) h0
    have h4 : |s| * |pD t s (b :: c')| ≤ (ρ : ℝ) * (dnR ρ (b :: c') : ℝ) :=
      mul_le_mul hs h2 (abs_nonneg _) h0
    have h5 := abs_add_le (t * pev c' t) (s * pD t s (b :: c'))
    rw [abs_mul, abs_mul] at h5
    linarith

/-- On `t ∈ [-2/5, 1/50]` the function lies between `-c` and `c`, where `c` is its value at
`t = -2/5` (that is, at `x = 0`). -/
theorem range_bounds {fbL : List ℚ} {r : ℝ} {f : X} (hf : ‖f - ev fbL‖ ≤ r)
    (hr : r ≤ 1 / 10 ^ 6) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ 0) (hlo : -(fbL.getD 1 0) + E + 1 / 10 ^ 5 ≤ 14 / 3)
    (hc : 49 / 50 ≤ evl (-2 / 5) f) {t : ℝ} (ht0 : -2 / 5 ≤ t) (ht1 : t ≤ 1 / 50) :
    -(evl (-2 / 5) f) ≤ evl t f ∧ evl t f ≤ evl (-2 / 5) f := by
  have hta : |t| ≤ ((2 / 5 : ℚ) : ℝ) := by
    push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsa : |(-2 / 5 : ℝ)| ≤ ((2 / 5 : ℚ) : ℝ) := by
    push_cast; exact abs_le.mpr ⟨by norm_num, by norm_num⟩
  have hta' : |t| ≤ 2 / 5 := by simpa using hta
  have hsa' : |(-2 / 5 : ℝ)| ≤ 2 / 5 := by simpa using hsa
  have split : ∀ τ : ℝ, |τ| ≤ 1 → evl τ f = pev fbL τ + evl τ (f - ev fbL) := by
    intro τ hτ
    rw [← evl_ev hτ, ← evl_add hτ]
    congr 1; abel
  have hδ := abs_evl_sub_evl_le hta' hsa' (f - ev fbL)
  have hD := abs_pD_sub_le hta hsa fbL
  have hE' : ((2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) : ℚ) : ℝ)
      ≤ (E : ℝ) := by exact_mod_cast hE
  have hup' : ((fbL.getD 1 0 : ℚ) : ℝ) + E + 1 / 10 ^ 5 ≤ 0 := by
    have h := castLe hup; push_cast at h; exact h
  have hlo' : -((fbL.getD 1 0 : ℚ) : ℝ) + E + 1 / 10 ^ 5 ≤ 14 / 3 := by
    have h := castLe hlo; push_cast at h; exact h
  have hsub := pev_sub t (-2 / 5) fbL
  have e1 := split t (hta'.trans (by norm_num))
  have e2 := split (-2 / 5) (hsa'.trans (by norm_num))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = pD t (-2 / 5) fbL := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = ((fbL.getD 1 0 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = evl t (f - ev fbL) - evl (-2 / 5) (f - ev fbL) := ⟨_, rfl⟩
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℝ, hh = t - -2 / 5 := ⟨_, rfl⟩
  rw [← hDdef, ← hhdef] at hsub
  rw [← hDdef, ← ha1] at hD
  rw [← ha1] at hup' hlo'
  rw [← hδdef, ← hhdef] at hδ
  have hh0 : 0 ≤ hh := by rw [hhdef]; linarith
  have hh1 : hh ≤ 21 / 50 := by rw [hhdef]; linarith
  have hDb := abs_le.mp (hD.trans hE')
  have hE0 : (0 : ℝ) ≤ E := (abs_nonneg _).trans (hD.trans hE')
  have hδb : |δ| ≤ 1 / 10 ^ 5 * hh := by
    have hn0 := norm_nonneg (f - ev fbL)
    have h1 : ‖f - ev fbL‖ * (5 / 3 * |hh|) ≤ 1 / 10 ^ 6 * (5 / 3 * |hh|) :=
      mul_le_mul_of_nonneg_right (hf.trans hr) (by positivity)
    rw [abs_of_nonneg hh0] at h1 hδ
    nlinarith
  have hδb' := abs_le.mp hδb
  have hdiff : evl t f - evl (-2 / 5) f = hh * D + δ := by
    rw [e1, e2, hδdef, ← hsub]; ring
  have p1 : 0 ≤ hh * ((a1 + E) - D) := mul_nonneg hh0 (by linarith [hDb.2])
  have p2 : 0 ≤ hh * (-(a1 + E + 1 / 10 ^ 5)) := mul_nonneg hh0 (by linarith)
  have p3 : 0 ≤ hh * (D - (a1 - E)) := mul_nonneg hh0 (by linarith [hDb.1])
  have p4 : 0 ≤ (21 / 50 - hh) * (-a1 + E + 1 / 10 ^ 5) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · nlinarith
  · nlinarith

/-- From a fixed point near the data to the Feigenbaum function, with an enclosure of `λ`. -/
theorem feigenbaum_of_data {fbL : List ℚ} {r : ℚ} (hH : Hyp (ev fbL) (r : ℝ))
    (hex : ∃ f : X, ‖f - ev fbL‖ ≤ (r : ℝ) ∧ T f = f)
    (hc0 : |pevQ fbL (-2 / 5) - 1| ≤ 1 / 100) (E : ℚ)
    (hE : 2 / 5 * nR (2 / 5) (fbL.drop 2) + 2 / 5 * dnR (2 / 5) (fbL.drop 1) ≤ E)
    (hup : fbL.getD 1 0 + E + 1 / 10 ^ 5 ≤ 0) (hlo : -(fbL.getD 1 0) + E + 1 / 10 ^ 5 ≤ 14 / 3)
    (l0 ε : ℚ) (hl : |lbQ fbL - l0| + r ≤ ε) :
    ∃ (g : ℝ → ℝ) (l : ℝ), AnalyticOnNhd ℝ g (Set.Icc (-1) 1) ∧ (∀ x, g (-x) = g x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, g x ∈ Set.Icc (-1 : ℝ) 1) ∧ g 0 = 1 ∧ g 1 = -l ∧
      |l - (l0 : ℝ)| ≤ (ε : ℝ) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (g (l * x)) = -l * g x := by
  obtain ⟨f, hf, hT⟩ := hex
  have ht : |(-2 / 5 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have hc : |evl (-2 / 5) (ev fbL) - 1| ≤ 1 / 100 := by
    have h := castLe hc0
    push_cast at h
    rw [evl_ev ht]
    have e1 := pev_cast fbL (-2 / 5)
    push_cast at e1
    rw [e1]
    exact h
  have hr2 : (r : ℝ) ≤ 1 / 100 := hH.r1.trans (by norm_num)
  have hcf : 49 / 50 ≤ evl (-2 / 5) f := by
    have h1 : |evl (-2 / 5) f - evl (-2 / 5) (ev fbL)| ≤ r := by
      rw [← evl_sub_eq ht]; exact (abs_evl_le ht _).trans hf
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp hc
    linarith [h2.1, h3.1]
  have hrange := fun (t : ℝ) (h0 : -2 / 5 ≤ t) (h1 : t ≤ 1 / 50) =>
    range_bounds hf hH.r1 E hE hup hlo hcf h0 h1
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := feigenbaum_of_fixed hH hf hT hc hrange
  refine ⟨g, lam f, h1, h2, h3, h4, h5, ?_, h6⟩
  have ha := hH.abs_lam hf
  rw [lam_ev] at ha
  have hl' := castLe hl
  push_cast at hl'
  have h7 := abs_sub_le (lam f) (lbQ fbL : ℝ) (l0 : ℝ)
  linarith

end Feigenbaum
