import FigureEight.FigureEightScaled

/-!
# The certificate format, its kernel checks, and their soundness

A `Cert` holds integer data at scale `S`: the approximate zero `(b̄, ρ̄)`, the preconditioner `m̄`,
products of these (checked by `derivedOK`), the columns of the approximate inverse on the head,
and rational bounds with a common denominator. `cert_bounds` turns passing Boolean checks into
the analytic hypotheses of the Newton–Kantorovich theorem.
-/

namespace FigureEight

structure Cert where
  S : ℕ
  S3 : ℕ
  S4 : ℕ
  S5 : ℕ
  N : ℕ
  L0 : ℕ
  tn : ℕ
  td : ℕ
  DEN : ℕ
  nbb : ℕ
  nbr : ℕ
  nrb : ℕ
  nrr : ℕ
  nAb : ℕ
  nAr : ℕ
  nM : ℕ
  nm : ℕ
  DY : ℕ
  nYb : ℕ
  nYr : ℕ
  bL : FS
  rL : FS
  mL : FS
  EL : FS
  P1L : FS
  P2L : FS
  mQL : FS
  mU1L : FS
  mU2L : FS
  G2L : FS
  colsB : List (FS × FS)
  colsR : List (FS × FS)

/-! ### Computable checks -/

def derivedOK (C : Cert) : Bool :=
  decide (C.S3 = C.S ^ 3) && decide (C.S4 = C.S ^ 4) && decide (C.S5 = C.S ^ 5) &&
  ldiv C.bL.1 C.bL.2 && decide (C.EL = fom C.bL) &&
  decide (C.P1L = fmul C.rL (fmul C.rL C.rL)) &&
  decide (C.P2L = fsmul 3 (fmul C.EL (fmul C.rL C.rL))) &&
  decide (C.mQL = fmul C.mL (fsmul 2 (fmul C.rL (fmul C.EL (frefl C.EL))))) &&
  decide (C.mU1L = fmul C.mL (fmul (fmul C.rL C.rL) (frefl C.EL))) &&
  decide (C.mU2L = fmul C.mL (fmul (fmul C.rL C.rL) C.EL)) &&
  decide (C.G2L = fmul (fmul C.rL C.rL) (fmul C.EL (frefl C.EL)))

/-- The `b`-row product of a column. -/
def Y1 (C : Cert) (d : FS × FS) : FS := fadd (fmul (fom d.1) C.P1L) (fmul d.2 C.P2L)

/-- The `ρ`-row product of a column. -/
def Y2 (C : Cert) (d : FS × FS) : FS :=
  fadd (fmul d.2 C.mQL) (fadd (fmul (fom d.1) C.mU1L) (fmul (frefl (fom d.1)) C.mU2L))

def colBok (C : Cert) (j : ℤ) (d : FS × FS) : Bool :=
  ldiv d.1.1 d.1.2 &&
  decide (omNum C.S C.S4 (fadd (fsingle j C.S) (fneg d.1)) (Y1 C d) * C.DEN ≤ C.nbb * C.S5) &&
  decide (lnorm (fneg (Y2 C d)).2 * C.DEN ≤ C.nrb * C.S5) &&
  decide (lnorm d.1.2 * C.DEN ≤ C.nAb * C.S) && decide (lnorm d.2.2 * C.DEN ≤ C.nAb * C.S)

def colRok (C : Cert) (j : ℤ) (d : FS × FS) : Bool :=
  ldiv d.1.1 d.1.2 &&
  decide (omNum C.S C.S4 (fneg d.1) (Y1 C d) * C.DEN ≤ C.nbr * C.S5) &&
  decide (lnorm (fadd (fsingle j C.S5) (fneg (Y2 C d))).2 * C.DEN ≤ C.nrr * C.S5) &&
  decide (lnorm d.1.2 * C.DEN ≤ C.nAr * C.S) && decide (lnorm d.2.2 * C.DEN ≤ C.nAr * C.S)

def colsOK (f : ℤ → FS × FS → Bool) : ℤ → List (FS × FS) → Bool
  | _, [] => true
  | j, d :: ds => f j d && colsOK f (j + 1) ds

theorem colsOK_append (f : ℤ → FS × FS → Bool) :
    ∀ (j : ℤ) (l1 l2 : List (FS × FS)),
      colsOK f j (l1 ++ l2) = (colsOK f j l1 && colsOK f (j + l1.length) l2) := by
  intro j l1 l2
  induction l1 generalizing j with
  | nil => simp [colsOK]
  | cons d l ih =>
    simp only [List.cons_append, colsOK, ih, Bool.and_assoc, List.length_cons]
    congr 3
    push_cast
    ring

def tailOK (C : Cert) : Bool :=
  decide (C.L0 ≤ C.N) &&
  decide ((lnormIn C.L0 C.P1L.1 C.P1L.2 + lnormOut C.L0 C.P1L.1 C.P1L.2 * (C.N + 1 - C.L0)) *
    C.DEN ≤ C.nbb * C.S3 * (C.N + 1) * (C.N + 1 - C.L0)) &&
  decide ((lnorm C.mU1L.2 + lnorm C.mU2L.2) * C.DEN ≤ C.nrb * C.S4 * (C.N + 1)) &&
  decide (C.tn * (lnormIn C.L0 C.P2L.1 C.P2L.2 + lnormOut C.L0 C.P2L.1 C.P2L.2 *
    (C.N + 1 - C.L0)) * C.DEN ≤ C.nbr * C.td * C.S3 * (C.N + 1 - C.L0)) &&
  decide (lnorm (fadd (fsingle 0 (C.td * C.S4)) (fneg (fsmul C.tn C.mQL))).2 * C.DEN ≤
    C.nrr * C.td * C.S4) &&
  decide (C.DEN ≤ C.nAb) && decide (C.tn * C.DEN ≤ C.nAr * C.td)

def boundsOK (C : Cert) : Bool :=
  decide (omNum C.S C.S4 C.bL (fneg (fmul C.EL C.P1L)) * C.DY ≤ C.nYb * C.S5) &&
  decide (lnorm (fmul C.mL (fadd C.G2L (fneg (fsingle 0 C.S4)))).2 * C.DY ≤ C.nYr * C.S5) &&
  decide (lnorm C.EL.2 * C.DEN ≤ C.nM * C.S) && decide (lnorm C.rL.2 * C.DEN ≤ C.nM * C.S) &&
  decide (lnorm C.mL.2 * C.DEN ≤ C.nm * C.S)

/-! ### Semantics -/

noncomputable def colVal (S : ℕ) (d : FS × FS) : L × L := (sc S 1 d.1, sc S 1 d.2)

noncomputable def Cert.bb (C : Cert) : L := sc C.S 1 C.bL
noncomputable def Cert.rb (C : Cert) : L := sc C.S 1 C.rL
noncomputable def Cert.mb (C : Cert) : L := sc C.S 1 C.mL
noncomputable def Cert.tau (C : Cert) : ℝ := (C.tn : ℝ) / C.td
noncomputable def Cert.A (C : Cert) : L × L →L[ℝ] L × L :=
  Aop C.N C.tau (C.colsB.map (colVal C.S)) (C.colsR.map (colVal C.S))
noncomputable def Cert.J (C : Cert) : L × L →L[ℝ] L × L := Jm C.bb C.rb C.mb

theorem sc_mul' (S p q n : ℕ) (h : p + q = n) (x y : FS) :
    sc S p x * sc S q y = sc S n (fmul x y) := by
  subst h; exact sc_mul S p q x y

/-- The algebraic facts that `derivedOK` certifies. -/
structure Derived (C : Cert) : Prop where
  hS3 : C.S3 = C.S ^ 3
  hS4 : C.S4 = C.S ^ 4
  hS5 : C.S5 = C.S ^ 5
  hE : omL C.bb = sc C.S 1 C.EL
  hP1 : C.rb ^ 3 = sc C.S 3 C.P1L
  hP2 : 3 * omL C.bb * C.rb ^ 2 = sc C.S 3 C.P2L
  hmQ : C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb))) = sc C.S 4 C.mQL
  hmU1 : C.mb * (C.rb ^ 2 * R (omL C.bb)) = sc C.S 4 C.mU1L
  hmU2 : C.mb * (C.rb ^ 2 * omL C.bb) = sc C.S 4 C.mU2L
  hG2 : C.rb ^ 2 * (omL C.bb * R (omL C.bb)) = sc C.S 4 C.G2L

theorem derived_of (C : Cert) (h : derivedOK C = true) : Derived C := by
  simp only [derivedOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, hdiv⟩, hE⟩, hP1⟩, hP2⟩, hmQ⟩, hmU1⟩, hmU2⟩, hG2⟩ := h
  have hEv : omL C.bb = sc C.S 1 C.EL := by
    rw [Cert.bb, sc_omL _ _ _ hdiv, hE]
  have hrr : C.rb ^ 2 = sc C.S 2 (fmul C.rL C.rL) := by
    rw [pow_two, Cert.rb, sc_mul' C.S 1 1 2 rfl]
  have hRE : R (omL C.bb) = sc C.S 1 (frefl C.EL) := by rw [hEv, sc_R]
  refine ⟨h3, h4, h5, hEv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP1, ← sc_mul' C.S 1 2 3 rfl, ← hrr, Cert.rb]; ring
  · rw [hP2, ← sc_smul, ← sc_mul' C.S 1 2 3 rfl, ← hrr, ← hEv, mul_assoc,
      ofNat_mul_eq_smul]
    push_cast
    rfl
  · rw [hmQ, ← sc_mul' C.S 1 3 4 rfl, ← sc_smul, ← sc_mul' C.S 1 2 3 rfl,
      ← sc_mul' C.S 1 1 2 rfl, ← hEv, ← hRE, ← Cert.rb, ← Cert.mb]
    rw [mul_assoc (2 : L), ofNat_mul_eq_smul]
    push_cast
    rw [mul_smul_comm]
  · rw [hmU1, ← sc_mul' C.S 1 3 4 rfl, ← sc_mul' C.S 2 1 3 rfl, ← hrr, ← hRE, ← Cert.mb]
  · rw [hmU2, ← sc_mul' C.S 1 3 4 rfl, ← sc_mul' C.S 2 1 3 rfl, ← hrr, ← hEv, ← Cert.mb]
  · rw [hG2, hrr, hRE, hEv, sc_mul' C.S 1 1 2 rfl, sc_mul' C.S 2 2 4 rfl]

/-! ### Column identities -/

theorem sc_Y1 (C : Cert) (d : FS × FS) :
    sc C.S 4 (Y1 C d) = sc C.S 1 (fom d.1) * sc C.S 3 C.P1L + sc C.S 1 d.2 * sc C.S 3 C.P2L := by
  rw [Y1, ← sc_add, ← sc_mul' C.S 1 3 4 rfl, ← sc_mul' C.S 1 3 4 rfl]

theorem sc_Y2 (C : Cert) (d : FS × FS) :
    sc C.S 5 (Y2 C d) = sc C.S 1 d.2 * sc C.S 4 C.mQL +
      (sc C.S 1 (fom d.1) * sc C.S 4 C.mU1L + sc C.S 1 (frefl (fom d.1)) * sc C.S 4 C.mU2L) := by
  rw [Y2, ← sc_add, ← sc_add, ← sc_mul' C.S 1 4 5 rfl, ← sc_mul' C.S 1 4 5 rfl,
    ← sc_mul' C.S 1 4 5 rfl]

theorem J_col (C : Cert) (hD : Derived C) (d : FS × FS) (hdiv : ldiv d.1.1 d.1.2 = true) :
    C.J (colVal C.S d) =
      (sc C.S 1 d.1 - omL (sc C.S 4 (Y1 C d)), sc C.S 5 (Y2 C d)) := by
  rw [Cert.J, Jm_apply, colVal, sc_Y1, sc_Y2]
  simp only
  rw [sc_omL _ _ _ hdiv, ← sc_R, hD.hP1, hD.hP2]
  refine Prod.ext ?_ ?_
  · simp only
    congr 2
    ring
  · simp only
    rw [← hD.hmQ, ← hD.hmU1, ← hD.hmU2]
    ring

/-! ### Walking the column lists -/

theorem colsOK_spec (f : ℤ → FS × FS → Bool) (g : FS × FS → L × L)
    (sel : L × L →L[ℝ] L) {k : ℤ} (x : L × L) (hx : sel x = e k) :
    ∀ (j0 : ℤ) (ws : List (FS × FS)), colsOK f j0 ws = true → j0 ≤ k →
      k < j0 + ws.length → ∃ d, headOp sel j0 (ws.map g) x = g d ∧ f k d = true := by
  intro j0 ws
  induction ws generalizing j0 with
  | nil => intro _ h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro h h1 h2
    simp only [colsOK, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    push_cast at h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨w, by rw [List.map_cons, headOp_self sel x hx], h.1⟩
    · obtain ⟨d, hd1, hd2⟩ := ih (j0 + 1) h.2 (by omega) (by omega)
      refine ⟨d, ?_, hd2⟩
      rw [List.map_cons, headOp_succ sel x hx j0 (by omega), hd1]

/-! ### From checks to bounds -/

theorem norm_prod_le {a b : L} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖(a, b)‖ ≤ r :=
  norm_prod_le_iff.mpr ⟨ha, hb⟩

theorem nat_div_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / b ≤ (c : ℝ) / d := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast h

/-- The bounds delivered by a passing certificate. -/
structure Bounds (C : Cert) : Prop where
  hZ : ∀ v, ‖v - C.J (C.A v)‖ ≤
    max (((C.nbb : ℝ) + C.nbr) / C.DEN) (((C.nrb : ℝ) + C.nrr) / C.DEN) * ‖v‖
  hY : ‖Fm C.mb (C.bb, C.rb)‖ ≤ max ((C.nYb : ℝ) / C.DY) ((C.nYr : ℝ) / C.DY)
  hA : ∀ v, ‖C.A v‖ ≤ (((C.nAb : ℝ) + C.nAr) / C.DEN) * ‖v‖
  hE : ‖omL C.bb‖ ≤ (C.nM : ℝ) / C.DEN
  hr : ‖C.rb‖ ≤ (C.nM : ℝ) / C.DEN
  hm : ‖C.mb‖ ≤ (C.nm : ℝ) / C.DEN
  hU : ‖(1 : L) - C.tau • (C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb))))‖ ≤
    (C.nrr : ℝ) / C.DEN

theorem cert_bounds (C : Cert) (hS : 0 < C.S) (hDEN : 0 < C.DEN) (hDY : 0 < C.DY)
    (htd : 0 < C.td) (h1 : derivedOK C = true)
    (h2 : colsOK (colBok C) (-(C.N : ℤ)) C.colsB = true)
    (h3 : colsOK (colRok C) (-(C.N : ℤ)) C.colsR = true)
    (h4 : C.colsB.length = 2 * C.N + 1) (h5 : C.colsR.length = 2 * C.N + 1)
    (h6 : tailOK C = true) (h7 : boundsOK C = true) : Bounds C := by
  have hD := derived_of C h1
  have hSr : (0 : ℝ) < C.S := by exact_mod_cast hS
  have hDr : (0 : ℝ) < C.DEN := by exact_mod_cast hDEN
  have htdr : (0 : ℝ) < C.td := by exact_mod_cast htd
  have hS5 : ((C.S5 : ℕ) : ℝ) = (C.S : ℝ) ^ 5 := by rw [hD.hS5]; push_cast; ring
  have hS4 : ((C.S4 : ℕ) : ℝ) = (C.S : ℝ) ^ 4 := by rw [hD.hS4]; push_cast; ring
  have hS3 : ((C.S3 : ℕ) : ℝ) = (C.S : ℝ) ^ 3 := by rw [hD.hS3]; push_cast; ring
  simp only [tailOK, boundsOK, Bool.and_eq_true, decide_eq_true_eq] at h6 h7
  obtain ⟨⟨⟨⟨⟨⟨hL0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := h6
  obtain ⟨⟨⟨⟨y1, y2⟩, m1⟩, m2⟩, m3⟩ := h7
  have hN1 : (0 : ℝ) < (C.N : ℝ) + 1 - C.L0 := by
    have : (C.L0 : ℝ) ≤ C.N := by exact_mod_cast hL0
    linarith
  have hcast : ((C.N + 1 - C.L0 : ℕ) : ℝ) = (C.N : ℝ) + 1 - C.L0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- the operator I - J A
  set Mop : L × L →L[ℝ] L × L := ContinuousLinearMap.id ℝ (L × L) - C.J.comp C.A with hMop
  have hMv : ∀ v, Mop v = v - C.J (C.A v) := fun v => rfl
  -- generic facts
  have hEn : ∀ j : ℤ, (e j : L) = sc C.S 1 (fsingle j (C.S : ℤ)) := by
    intro j; have := e_eq_sc C.S 1 hS j; simpa using this
  -- head columns, b
  have headB : ∀ k : ℤ, k.natAbs ≤ C.N →
      ‖(Mop (e k, 0)).1‖ ≤ (C.nbb : ℝ) / C.DEN ∧ ‖(Mop (e k, 0)).2‖ ≤ (C.nrb : ℝ) / C.DEN ∧
        ‖C.A (e k, 0)‖ ≤ (C.nAb : ℝ) / C.DEN := by
    intro k hk
    obtain ⟨d, hd, hok⟩ := colsOK_spec (colBok C) (colVal C.S) (ContinuousLinearMap.fst ℝ L L)
      (k := k) (e k, 0) rfl (-(C.N : ℤ)) C.colsB h2 (by omega) (by rw [h4]; push_cast; omega)
    simp only [colBok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hdiv, c1⟩, c2⟩, c3⟩, c4⟩ := hok
    have hAk : C.A (e k, 0) = colVal C.S d := by
      rw [Cert.A, Aop_head_b _ _ _ _ hk, hd]
    rw [hMv, hAk, J_col C hD d hdiv]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_sub]
      have e1 : e k - (sc C.S 1 d.1 - omL (sc C.S 4 (Y1 C d))) =
          sc C.S 1 (fadd (fsingle k C.S) (fneg d.1)) + omL (sc C.S 4 (Y1 C d)) := by
        rw [← sc_add, ← sc_neg, ← hEn]; abel
      rw [e1]
      refine (omNum_sound_sc C.S 1 4 hS _ _).trans ?_
      rw [pow_one, ← hD.hS4, show (1 + 4 : ℕ) = 5 from rfl, ← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDEN c1
    · simp only [Prod.snd_sub, zero_sub]
      rw [sc_neg]
      refine (norm_sc_le C.S 5 hS _).trans ?_
      rw [← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDEN c2
    · rw [colVal]
      refine norm_prod_le ((norm_sc_le C.S 1 hS _).trans ?_) ((norm_sc_le C.S 1 hS _).trans ?_)
      · rw [pow_one]; exact nat_div_le hS hDEN c3
      · rw [pow_one]; exact nat_div_le hS hDEN c4
  -- head columns, ρ
  have headR : ∀ k : ℤ, k.natAbs ≤ C.N →
      ‖(Mop (0, e k)).1‖ ≤ (C.nbr : ℝ) / C.DEN ∧ ‖(Mop (0, e k)).2‖ ≤ (C.nrr : ℝ) / C.DEN ∧
        ‖C.A (0, e k)‖ ≤ (C.nAr : ℝ) / C.DEN := by
    intro k hk
    obtain ⟨d, hd, hok⟩ := colsOK_spec (colRok C) (colVal C.S) (ContinuousLinearMap.snd ℝ L L)
      (k := k) (0, e k) rfl (-(C.N : ℤ)) C.colsR h3 (by omega) (by rw [h5]; push_cast; omega)
    simp only [colRok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hdiv, c1⟩, c2⟩, c3⟩, c4⟩ := hok
    have hAk : C.A (0, e k) = colVal C.S d := by
      rw [Cert.A, Aop_head_r _ _ _ _ hk, hd]
    rw [hMv, hAk, J_col C hD d hdiv]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_sub, zero_sub]
      have e1 : -(sc C.S 1 d.1 - omL (sc C.S 4 (Y1 C d))) =
          sc C.S 1 (fneg d.1) + omL (sc C.S 4 (Y1 C d)) := by
        rw [← sc_neg]; abel
      rw [e1]
      refine (omNum_sound_sc C.S 1 4 hS _ _).trans ?_
      rw [pow_one, ← hD.hS4, show (1 + 4 : ℕ) = 5 from rfl, ← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDEN c1
    · simp only [Prod.snd_sub]
      have e1 : e k - sc C.S 5 (Y2 C d) = sc C.S 5 (fadd (fsingle k C.S5) (fneg (Y2 C d))) := by
        rw [← sc_add, ← sc_neg, hD.hS5]
        have := e_eq_sc C.S 5 hS k
        rw [← this]
        abel
      rw [e1]
      refine (norm_sc_le C.S 5 hS _).trans ?_
      rw [← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDEN c2
    · rw [colVal]
      refine norm_prod_le ((norm_sc_le C.S 1 hS _).trans ?_) ((norm_sc_le C.S 1 hS _).trans ?_)
      · rw [pow_one]; exact nat_div_le hS hDEN c3
      · rw [pow_one]; exact nat_div_le hS hDEN c4
  -- tail columns
  have hP1n : ∀ j : ℤ, C.N < j.natAbs → ‖omL (e j * sc C.S 3 C.P1L)‖ ≤
      ((lnormIn C.L0 C.P1L.1 C.P1L.2 : ℝ) / ((C.N : ℝ) + 1 - C.L0) +
        lnormOut C.L0 C.P1L.1 C.P1L.2) / (C.S : ℝ) ^ 3 := by
    intro j hj
    rw [sc, mul_smul_comm, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_omL_e_mul_le hL0 hj _) (by positivity)
  have hP2n : ∀ j : ℤ, C.N < j.natAbs → ‖omL (e j * sc C.S 3 C.P2L)‖ ≤
      ((lnormIn C.L0 C.P2L.1 C.P2L.2 : ℝ) / ((C.N : ℝ) + 1 - C.L0) +
        lnormOut C.L0 C.P2L.1 C.P2L.2) / (C.S : ℝ) ^ 3 := by
    intro j hj
    rw [sc, mul_smul_comm, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_omL_e_mul_le hL0 hj _) (by positivity)
  have tailB : ∀ j : ℤ, C.N < j.natAbs →
      ‖(Mop (e j, 0)).1‖ ≤ (C.nbb : ℝ) / C.DEN ∧ ‖(Mop (e j, 0)).2‖ ≤ (C.nrb : ℝ) / C.DEN ∧
        ‖C.A (e j, 0)‖ ≤ (C.nAb : ℝ) / C.DEN := by
    intro j hj
    have hAj : C.A (e j, 0) = (e j, 0) := by
      rw [Cert.A]; exact Aop_tail_b _ _ _ _ (by simp [h4]) hj
    have hom := om_abs_le_tail hj
    have hN0 : (0 : ℝ) < (C.N : ℝ) + 1 := by positivity
    rw [hMv, hAj, Cert.J, Jm_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_sub, mul_zero, add_zero, omL_e, sub_sub_cancel]
      rw [hD.hP1, mul_smul_comm, map_smul, norm_smul, Real.norm_eq_abs, mul_comm (sc _ _ _)]
      calc |om j| * ‖omL (e j * sc C.S 3 C.P1L)‖
          ≤ 1 / ((C.N : ℝ) + 1) * (((lnormIn C.L0 C.P1L.1 C.P1L.2 : ℝ) /
              ((C.N : ℝ) + 1 - C.L0) + lnormOut C.L0 C.P1L.1 C.P1L.2) / (C.S : ℝ) ^ 3) :=
            mul_le_mul hom (hP1n j hj) (norm_nonneg _) (by positivity)
        _ ≤ (C.nbb : ℝ) / C.DEN := by
            have t1' : (((lnormIn C.L0 C.P1L.1 C.P1L.2 + lnormOut C.L0 C.P1L.1 C.P1L.2 *
                (C.N + 1 - C.L0)) * C.DEN : ℕ) : ℝ) ≤
                ((C.nbb * C.S3 * (C.N + 1) * (C.N + 1 - C.L0) : ℕ) : ℝ) := by exact_mod_cast t1
            push_cast at t1'
            rw [hcast, hS3] at t1'
            have eq : 1 / ((C.N : ℝ) + 1) * (((lnormIn C.L0 C.P1L.1 C.P1L.2 : ℝ) /
              ((C.N : ℝ) + 1 - C.L0) + lnormOut C.L0 C.P1L.1 C.P1L.2) / (C.S : ℝ) ^ 3) =
              ((lnormIn C.L0 C.P1L.1 C.P1L.2 : ℝ) + lnormOut C.L0 C.P1L.1 C.P1L.2 *
                ((C.N : ℝ) + 1 - C.L0)) /
                ((C.S : ℝ) ^ 3 * ((C.N : ℝ) + 1) * ((C.N : ℝ) + 1 - C.L0)) := by
              field_simp
            rw [eq, div_le_div_iff₀ (by positivity) hDr]
            linarith [t1']
    · simp only [Prod.snd_sub, zero_sub, mul_zero, zero_add, omL_e, R_smul, R_e, norm_neg]
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, mul_smul_comm, mul_smul_comm, norm_smul,
        Real.norm_eq_abs]
      have e2 : C.mb * (C.rb ^ 2 * (R (omL C.bb) * e j + omL C.bb * e (-j))) =
          e j * sc C.S 4 C.mU1L + e (-j) * sc C.S 4 C.mU2L := by
        rw [← hD.hmU1, ← hD.hmU2]; ring
      rw [e2]
      have b1 : ‖e j * sc C.S 4 C.mU1L + e (-j) * sc C.S 4 C.mU2L‖ ≤
          ((lnorm C.mU1L.2 : ℝ) + lnorm C.mU2L.2) / (C.S : ℝ) ^ 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [add_div]
        exact add_le_add ((norm_e_mul_le _ _).trans (norm_sc_le _ _ hS _))
          ((norm_e_mul_le _ _).trans (norm_sc_le _ _ hS _))
      calc |om j| * ‖e j * sc C.S 4 C.mU1L + e (-j) * sc C.S 4 C.mU2L‖
          ≤ 1 / ((C.N : ℝ) + 1) * (((lnorm C.mU1L.2 : ℝ) + lnorm C.mU2L.2) / (C.S : ℝ) ^ 4) :=
            mul_le_mul hom b1 (norm_nonneg _) (by positivity)
        _ ≤ (C.nrb : ℝ) / C.DEN := by
            have t2' : (((lnorm C.mU1L.2 + lnorm C.mU2L.2) * C.DEN : ℕ) : ℝ) ≤
                ((C.nrb * C.S4 * (C.N + 1) : ℕ) : ℝ) := by exact_mod_cast t2
            push_cast at t2'
            rw [hS4] at t2'
            have eq : 1 / ((C.N : ℝ) + 1) * (((lnorm C.mU1L.2 : ℝ) + lnorm C.mU2L.2) /
              (C.S : ℝ) ^ 4) = ((lnorm C.mU1L.2 : ℝ) + lnorm C.mU2L.2) /
              ((C.S : ℝ) ^ 4 * ((C.N : ℝ) + 1)) := by field_simp
            rw [eq, div_le_div_iff₀ (by positivity) hDr]
            linarith [t2']
    · rw [norm_prod_le_iff]
      refine ⟨?_, ?_⟩
      · rw [norm_e]
        rw [le_div_iff₀ hDr, one_mul]
        exact_mod_cast t5
      · simp only [norm_zero]; positivity
  have hU : ‖(1 : L) - C.tau • (C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb))))‖ ≤
      (C.nrr : ℝ) / C.DEN := by
    have h1' : ((C.td : ℝ)⁻¹) • sc C.S 4 (fsingle 0 (C.td * C.S4)) = 1 := by
      rw [sc, val_fsingle, smul_smul, smul_smul, e_zero, hD.hS4]
      convert one_smul ℝ (1 : L) using 2
      have htd0 : (C.td : ℝ) ≠ 0 := htdr.ne'
      have hS0 : (C.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
      push_cast
      field_simp
    have hW : (1 : L) - C.tau • (C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb)))) =
        (C.td : ℝ)⁻¹ • sc C.S 4 (fadd (fsingle 0 (C.td * C.S4)) (fneg (fsmul C.tn C.mQL))) := by
      rw [hD.hmQ, ← sc_add, ← sc_neg, ← sc_smul, smul_add, h1', smul_neg, smul_smul,
        sub_eq_add_neg]
      unfold Cert.tau
      congr 3
      push_cast
      ring
    rw [hW, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htdr]
    calc (C.td : ℝ)⁻¹ * ‖sc C.S 4 (fadd (fsingle 0 (C.td * C.S4))
          (fneg (fsmul C.tn C.mQL)))‖
        ≤ (C.td : ℝ)⁻¹ * ((lnorm (fadd (fsingle 0 (C.td * C.S4))
            (fneg (fsmul C.tn C.mQL))).2 : ℝ) / (C.S : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (norm_sc_le _ _ hS _) (by positivity)
      _ ≤ (C.nrr : ℝ) / C.DEN := by
          have t4' : ((lnorm (fadd (fsingle 0 (C.td * C.S4)) (fneg (fsmul C.tn C.mQL))).2 *
              C.DEN : ℕ) : ℝ) ≤ ((C.nrr * C.td * C.S4 : ℕ) : ℝ) := by exact_mod_cast t4
          push_cast at t4'
          rw [hS4] at t4'
          have eq : (C.td : ℝ)⁻¹ * ((lnorm (fadd (fsingle 0 (C.td * C.S4))
            (fneg (fsmul C.tn C.mQL))).2 : ℝ) / (C.S : ℝ) ^ 4) =
            (lnorm (fadd (fsingle 0 (C.td * C.S4)) (fneg (fsmul C.tn C.mQL))).2 : ℝ) /
              (C.td * (C.S : ℝ) ^ 4) := by field_simp
          rw [eq, div_le_div_iff₀ (by positivity) hDr]
          linarith [t4']
  have tailR : ∀ j : ℤ, C.N < j.natAbs →
      ‖(Mop (0, e j)).1‖ ≤ (C.nbr : ℝ) / C.DEN ∧ ‖(Mop (0, e j)).2‖ ≤ (C.nrr : ℝ) / C.DEN ∧
        ‖C.A (0, e j)‖ ≤ (C.nAr : ℝ) / C.DEN := by
    intro j hj
    have hAj : C.A (0, e j) = (0, C.tau • e j) := by
      rw [Cert.A]; exact Aop_tail_r _ _ _ _ (by simp [h5]) hj
    have htau : 0 ≤ C.tau := by unfold Cert.tau; positivity
    rw [hMv, hAj, Cert.J, Jm_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_sub, map_zero, mul_zero, zero_add, zero_sub, sub_neg_eq_add]
      rw [hD.hP2, mul_smul_comm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg htau,
        mul_comm (sc _ _ _)]
      calc C.tau * ‖omL (e j * sc C.S 3 C.P2L)‖
          ≤ C.tau * (((lnormIn C.L0 C.P2L.1 C.P2L.2 : ℝ) /
              ((C.N : ℝ) + 1 - C.L0) + lnormOut C.L0 C.P2L.1 C.P2L.2) / (C.S : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hP2n j hj) htau
        _ ≤ (C.nbr : ℝ) / C.DEN := by
            have t3' : ((C.tn * (lnormIn C.L0 C.P2L.1 C.P2L.2 + lnormOut C.L0 C.P2L.1 C.P2L.2 *
                (C.N + 1 - C.L0)) * C.DEN : ℕ) : ℝ) ≤
                ((C.nbr * C.td * C.S3 * (C.N + 1 - C.L0) : ℕ) : ℝ) := by exact_mod_cast t3
            push_cast at t3'
            rw [hcast, hS3] at t3'
            unfold Cert.tau
            have eq : (C.tn : ℝ) / C.td * (((lnormIn C.L0 C.P2L.1 C.P2L.2 : ℝ) /
              ((C.N : ℝ) + 1 - C.L0) + lnormOut C.L0 C.P2L.1 C.P2L.2) / (C.S : ℝ) ^ 3) =
              (C.tn : ℝ) * ((lnormIn C.L0 C.P2L.1 C.P2L.2 : ℝ) + lnormOut C.L0 C.P2L.1 C.P2L.2 *
                ((C.N : ℝ) + 1 - C.L0)) /
                (C.td * (C.S : ℝ) ^ 3 * ((C.N : ℝ) + 1 - C.L0)) := by field_simp
            rw [eq, div_le_div_iff₀ (by positivity) hDr]
            linarith [t3']
    · simp only [Prod.snd_sub, map_zero, R_zero, mul_zero, add_zero]
      have e2 : e j - C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb)) * (C.tau • e j)) =
          e j * (1 - C.tau • (C.mb * (2 * C.rb * (omL C.bb * R (omL C.bb))))) := by
        simp only [Algebra.smul_def]; ring
      rw [e2]
      exact (norm_e_mul_le _ _).trans hU
    · rw [norm_prod_le_iff]
      refine ⟨by simp only [norm_zero]; positivity, ?_⟩
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg htau]
      unfold Cert.tau
      exact nat_div_le htd hDEN t6
  -- assemble
  have all_b : ∀ j : ℤ, ‖(Mop (e j, 0)).1‖ ≤ (C.nbb : ℝ) / C.DEN ∧
      ‖(Mop (e j, 0)).2‖ ≤ (C.nrb : ℝ) / C.DEN ∧ ‖C.A (e j, 0)‖ ≤ (C.nAb : ℝ) / C.DEN := by
    intro j
    by_cases hj : j.natAbs ≤ C.N
    · exact headB j hj
    · exact tailB j (by omega)
  have all_r : ∀ j : ℤ, ‖(Mop (0, e j)).1‖ ≤ (C.nbr : ℝ) / C.DEN ∧
      ‖(Mop (0, e j)).2‖ ≤ (C.nrr : ℝ) / C.DEN ∧ ‖C.A (0, e j)‖ ≤ (C.nAr : ℝ) / C.DEN := by
    intro j
    by_cases hj : j.natAbs ≤ C.N
    · exact headR j hj
    · exact tailR j (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hU⟩
  · intro v
    have := norm_le_of_cols Mop (fun j => (all_b j).1) (fun j => (all_r j).1)
      (fun j => (all_b j).2.1) (fun j => (all_r j).2.1) v
    rw [hMv] at this
    convert this using 2; simp only [add_div]
  · rw [Fm, norm_prod_le_iff]
    have hDYr : (0 : ℝ) < C.DY := by exact_mod_cast hDY
    constructor
    · simp only
      have e1 : C.bb - omL (omL C.bb * C.rb ^ 3) =
          sc C.S 1 C.bL + omL (sc C.S 4 (fneg (fmul C.EL C.P1L))) := by
        rw [hD.hE, hD.hP1, sc_mul' C.S 1 3 4 rfl, ← sc_neg, map_neg, Cert.bb]
        abel
      rw [e1]
      refine ((omNum_sound_sc C.S 1 4 hS _ _).trans ?_).trans (le_max_left _ _)
      rw [pow_one, ← hD.hS4, show (1 + 4 : ℕ) = 5 from rfl, ← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDY y1
    · simp only
      have e1 : C.mb * (C.rb ^ 2 * (omL C.bb * R (omL C.bb)) - 1) =
          sc C.S 5 (fmul C.mL (fadd C.G2L (fneg (fsingle 0 C.S4)))) := by
        rw [hD.hG2, ← sc_mul' C.S 1 4 5 rfl, ← sc_add, ← sc_neg, Cert.mb, hD.hS4]
        rw [← one_eq_sc C.S 4 hS]
        ring
      rw [e1]
      refine ((norm_sc_le C.S 5 hS _).trans ?_).trans (le_max_right _ _)
      rw [← hS5]
      exact nat_div_le (by rw [hD.hS5]; positivity) hDY y2
  · intro v
    have := norm_le_of_cols' C.A (fun j => (all_b j).2.2) (fun j => (all_r j).2.2) v
    convert this using 2
    rw [add_div]
  · rw [hD.hE]
    refine (norm_sc_le C.S 1 hS _).trans ?_
    rw [pow_one]; exact nat_div_le hS hDEN m1
  · rw [Cert.rb]
    refine (norm_sc_le C.S 1 hS _).trans ?_
    rw [pow_one]; exact nat_div_le hS hDEN m2
  · rw [Cert.mb]
    refine (norm_sc_le C.S 1 hS _).trans ?_
    rw [pow_one]; exact nat_div_le hS hDEN m3

end FigureEight
