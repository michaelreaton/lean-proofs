import FigureEight.FigureEightList
import FigureEight.FigureEightNewton

/-!
# The choreography map, its derivative, and the approximate inverse

Unknowns `u = (b, ρ) ∈ L × L`. With `Ω` the multiplier `ω k = σ k / k` and `R` the reflection,
`E = Ω b` and
`F (b, ρ) = (b − Ω (E ρ³), m̄ (ρ² E R(E) − 1))`.
`Jm` is the derivative of `F` at `ū = (b̄, ρ̄)` and `Nm` the nonlinear remainder;
`Fm_expand` is the exact identity `F (ū + h) = F ū + J h + N h`.

The approximate inverse `Aop` is a finite list of columns on the head `|k| ≤ N` and a diagonal
on the tail. Bounds on `I − J A` follow from bounds on its columns (`norm_le_of_cols`).
-/

namespace FigureEight

/-! ### The multiplier `ω k = σ k / k` -/

theorem sig_zero : sig 0 = 0 := by decide

noncomputable def om (k : ℤ) : ℝ := (sig k : ℝ) / k

theorem om_zero : om 0 = 0 := by simp [om]

theorem om_abs_le_inv {k : ℤ} (hk : k ≠ 0) : |om k| ≤ 1 / |(k : ℝ)| := by
  unfold om
  rw [abs_div]
  have hpos : (0 : ℝ) < |(k : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hk
  exact div_le_div_of_nonneg_right (sig_abs_le k) hpos.le

theorem om_abs_le (k : ℤ) : |om k| ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [om_zero]
  · refine (om_abs_le_inv hk).trans ?_
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : ((1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using this
    rw [div_le_one (by linarith)]
    exact h2

/-- The operator `Ω`. -/
noncomputable def omL : L →L[ℝ] L := dm om om_abs_le

theorem omL_e (k : ℤ) : omL (e k) = om k • e k := dm_e _ _ k

theorem norm_omL_le (a : L) : ‖omL a‖ ≤ ‖a‖ := norm_dm_le _ _ a

theorem omL_toL_kmul : ∀ (o : ℤ) (l : List ℤ), omL (toL o (lkmul o l)) = toL o (lsig o l) := by
  intro o l
  induction l generalizing o with
  | nil => simp [lkmul, lsig, toL_nil]
  | cons a l ih =>
    rw [lkmul, lsig, toL_cons, toL_cons, map_add, map_smul, ih, omL_e, smul_smul]
    congr 2
    rcases eq_or_ne o 0 with rfl | ho
    · simp [om_zero, sig_zero]
    · unfold om
      have ho' : (o : ℝ) ≠ 0 := by exact_mod_cast ho
      push_cast
      field_simp

theorem omL_val_kmul (x : FS) : omL (val (fkmul x)) = val (fsig x) := omL_toL_kmul x.1 x.2

/-- Weighted norm sum `∑ |ω (o + i)| |l i|`. -/
noncomputable def wsum : ℤ → List ℤ → ℝ
  | _, [] => 0
  | o, a :: l => |om o| * |(a : ℝ)| + wsum (o + 1) l

theorem norm_omL_toL_le : ∀ (o : ℤ) (l : List ℤ), ‖omL (toL o l)‖ ≤ wsum o l := by
  intro o l
  induction l generalizing o with
  | nil => simp [toL_nil, wsum]
  | cons a l ih =>
    rw [toL_cons, map_add, map_smul, omL_e, wsum, smul_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_mul, mul_comm]

/-! ### Tail bounds for `Ω (e j * P)` with `|j| > N` -/

/-- `∑ |l i|` over entries with `|o + i| ≤ L0`. -/
def lnormIn (L0 : ℕ) : ℤ → List ℤ → ℕ
  | _, [] => 0
  | o, a :: l => (if o.natAbs ≤ L0 then a.natAbs else 0) + lnormIn L0 (o + 1) l

/-- `∑ |l i|` over entries with `|o + i| > L0`. -/
def lnormOut (L0 : ℕ) : ℤ → List ℤ → ℕ
  | _, [] => 0
  | o, a :: l => (if o.natAbs ≤ L0 then 0 else a.natAbs) + lnormOut L0 (o + 1) l

theorem om_shift_le {N L0 : ℕ} (hL : L0 ≤ N) {j l : ℤ} (hj : N < j.natAbs) (hl : l.natAbs ≤ L0) :
    |om (l + j)| ≤ 1 / ((N : ℝ) + 1 - L0) := by
  have hlj : (N + 1 - L0 : ℤ) ≤ |l + j| := by
    have h1 : |j| ≤ |l + j| + |l| := by
      have := abs_sub (l + j) l
      simpa using this
    have h2 : (|j| : ℤ) = (j.natAbs : ℤ) := Int.abs_eq_natAbs j
    have h3 : (|l| : ℤ) = (l.natAbs : ℤ) := Int.abs_eq_natAbs l
    omega
  have hne : l + j ≠ 0 := by
    intro h
    rw [h] at hlj
    simp at hlj
    omega
  refine (om_abs_le_inv hne).trans ?_
  have hpos : (0 : ℝ) < (N : ℝ) + 1 - L0 := by
    have : (L0 : ℝ) ≤ N := by exact_mod_cast hL
    linarith
  have hlj' : (N : ℝ) + 1 - L0 ≤ |((l + j : ℤ) : ℝ)| := by
    have : (((N + 1 - L0 : ℤ)) : ℝ) ≤ ((|l + j| : ℤ) : ℝ) := by exact_mod_cast hlj
    simpa [Int.cast_abs] using this
  exact one_div_le_one_div_of_le hpos hlj'

theorem wsum_shift_le {N L0 : ℕ} (hL : L0 ≤ N) {j : ℤ} (hj : N < j.natAbs) :
    ∀ (o : ℤ) (l : List ℤ),
      wsum (o + j) l ≤ (lnormIn L0 o l : ℝ) / ((N : ℝ) + 1 - L0) + lnormOut L0 o l := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 - L0 := by
    have : (L0 : ℝ) ≤ N := by exact_mod_cast hL
    linarith
  intro o l
  induction l generalizing o with
  | nil => simp [wsum, lnormIn, lnormOut]
  | cons a l ih =>
    rw [wsum, lnormIn, lnormOut]
    have ih' := ih (o + 1)
    rw [show o + 1 + j = o + j + 1 by ring] at ih'
    have habs : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases ho : o.natAbs ≤ L0
    · simp only [ho, ite_true, Nat.cast_add, zero_add]
      have h1 := om_shift_le hL hj ho
      have h2 : |om (o + j)| * |(a : ℝ)| ≤ (a.natAbs : ℝ) / ((N : ℝ) + 1 - L0) := by
        rw [habs, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      rw [add_div]
      linarith
    · simp only [ho, ite_false, Nat.cast_add, zero_add]
      have h2 : |om (o + j)| * |(a : ℝ)| ≤ (a.natAbs : ℝ) := by
        rw [habs]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (om_abs_le _)
      linarith

/-- The tail bound `‖Ω (e j * val P)‖ ≤ inner / (N + 1 - L0) + outer` for `|j| > N`. -/
theorem norm_omL_e_mul_le {N L0 : ℕ} (hL : L0 ≤ N) {j : ℤ} (hj : N < j.natAbs) (P : FS) :
    ‖omL (e j * val P)‖ ≤
      (lnormIn L0 P.1 P.2 : ℝ) / ((N : ℝ) + 1 - L0) + lnormOut L0 P.1 P.2 := by
  unfold val
  rw [e_mul_toL, add_comm]
  exact (norm_omL_toL_le _ _).trans (wsum_shift_le hL hj _ _)

theorem om_abs_le_tail {N : ℕ} {j : ℤ} (hj : N < j.natAbs) : |om j| ≤ 1 / ((N : ℝ) + 1) := by
  have h := om_shift_le (L0 := 0) (Nat.zero_le N) hj (l := 0) (by simp)
  simpa using h

/-! ### The map, its derivative and remainder -/

/-- The choreography map in the unknowns `(b, ρ)`. -/
noncomputable def Fm (mb : L) (u : L × L) : L × L :=
  (u.1 - omL (omL u.1 * u.2 ^ 3), mb * (u.2 ^ 2 * (omL u.1 * R (omL u.1)) - 1))

/-- Left multiplication as a continuous linear map. -/
noncomputable def mulL (a : L) : L →L[ℝ] L := ContinuousLinearMap.mul ℝ L a

theorem mulL_apply (a x : L) : mulL a x = a * x := rfl

/-- The derivative at `ū = (bb, rb)`. -/
noncomputable def Jm (bb rb mb : L) : L × L →L[ℝ] L × L :=
  ((ContinuousLinearMap.fst ℝ L L) -
      omL.comp (((mulL (rb ^ 3)).comp (omL.comp (ContinuousLinearMap.fst ℝ L L))) +
        (mulL (3 * omL bb * rb ^ 2)).comp (ContinuousLinearMap.snd ℝ L L))).prod
    ((mulL mb).comp
      ((mulL (2 * rb * (omL bb * R (omL bb)))).comp (ContinuousLinearMap.snd ℝ L L) +
        (mulL (rb ^ 2)).comp
          ((mulL (R (omL bb))).comp (omL.comp (ContinuousLinearMap.fst ℝ L L)) +
            (mulL (omL bb)).comp (RL.comp (omL.comp (ContinuousLinearMap.fst ℝ L L))))))

theorem Jm_apply (bb rb mb : L) (h : L × L) :
    Jm bb rb mb h =
      (h.1 - omL (rb ^ 3 * omL h.1 + 3 * omL bb * rb ^ 2 * h.2),
        mb * (2 * rb * (omL bb * R (omL bb)) * h.2 +
          rb ^ 2 * (R (omL bb) * omL h.1 + omL bb * R (omL h.1)))) := rfl

/-- The nonlinear remainder. -/
noncomputable def Nm (bb rb mb : L) (h : L × L) : L × L :=
  (-omL (rem4 (omL bb) rb rb rb (omL h.1) h.2 h.2 h.2),
    mb * rem4 rb rb (omL bb) (R (omL bb)) h.2 h.2 (omL h.1) (R (omL h.1)))

theorem Nm_zero (bb rb mb : L) : Nm bb rb mb 0 = 0 := by
  simp only [Nm, Prod.fst_zero, Prod.snd_zero, map_zero, R_zero, rem4_zero, neg_zero, mul_zero]
  rfl

theorem Fm_expand (bb rb mb : L) (h : L × L) :
    Fm mb ((bb, rb) + h) = Fm mb (bb, rb) + Jm bb rb mb h + Nm bb rb mb h := by
  obtain ⟨h1, h2⟩ := h
  rw [Jm_apply]
  simp only [Fm, Nm, Prod.mk_add_mk]
  set E := omL bb with hE
  set ε := omL h1 with hε
  have hb : omL (bb + h1) = E + ε := map_add _ _ _
  rw [hb, R_add]
  have k1 : (E + ε) * (rb + h2) ^ 3 =
      E * rb ^ 3 + (rb ^ 3 * ε + 3 * E * rb ^ 2 * h2) + rem4 E rb rb rb ε h2 h2 h2 := by
    unfold rem4; ring
  rw [k1, map_add, map_add]
  refine Prod.ext ?_ ?_
  · show _ = _ + _ + _
    abel_nf
  · show _ = _ + _ + _
    unfold rem4
    ring

theorem Nm_lip (bb rb mb : L) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hE : ‖omL bb‖ ≤ M) (hr : ‖rb‖ ≤ M) (h h' : L × L) (hh : ‖h‖ ≤ s) (hh' : ‖h'‖ ≤ s) :
    ‖Nm bb rb mb h - Nm bb rb mb h'‖ ≤ max 1 ‖mb‖ * (12 * s * (M + s) ^ 2) * ‖h - h'‖ := by
  have hRE : ‖R (omL bb)‖ ≤ M := by rw [norm_R]; exact hE
  have p1 : ‖omL h.1‖ ≤ s := (norm_omL_le _).trans ((norm_fst_le h).trans hh)
  have q1 : ‖omL h'.1‖ ≤ s := (norm_omL_le _).trans ((norm_fst_le h').trans hh')
  have p1R : ‖R (omL h.1)‖ ≤ s := by rw [norm_R]; exact p1
  have q1R : ‖R (omL h'.1)‖ ≤ s := by rw [norm_R]; exact q1
  have p2 : ‖h.2‖ ≤ s := (norm_snd_le h).trans hh
  have q2 : ‖h'.2‖ ≤ s := (norm_snd_le h').trans hh'
  set d := ‖h - h'‖
  have d1 : ‖omL h.1 - omL h'.1‖ ≤ d := by
    rw [← map_sub]
    exact (norm_omL_le _).trans (by rw [← Prod.fst_sub]; exact norm_fst_le _)
  have d1R : ‖R (omL h.1) - R (omL h'.1)‖ ≤ d := by rw [← R_sub, norm_R]; exact d1
  have d2 : ‖h.2 - h'.2‖ ≤ d := by rw [← Prod.snd_sub]; exact norm_snd_le _
  have b1 := rem4_lip (omL bb) rb rb rb (omL h.1) h.2 h.2 h.2 (omL h'.1) h'.2 h'.2 h'.2 hM hs
    hE hr hr hr p1 p2 p2 p2 q1 q2 q2 q2 d1 d2 d2 d2
  have b2 := rem4_lip rb rb (omL bb) (R (omL bb)) h.2 h.2 (omL h.1) (R (omL h.1))
    h'.2 h'.2 (omL h'.1) (R (omL h'.1)) hM hs hr hr hE hRE p2 p2 p1 p1R q2 q2 q1 q1R d2 d2 d1 d1R
  set B := 12 * s * (M + s) ^ 2 * d with hB
  have hB0 : 0 ≤ B := by positivity
  rw [norm_prod_le_iff]
  constructor
  · simp only [Nm, Prod.fst_sub]
    rw [neg_sub_neg, ← map_sub]
    refine (norm_omL_le _).trans ?_
    rw [norm_sub_rev]
    refine b1.trans ?_
    rw [show max 1 ‖mb‖ * (12 * s * (M + s) ^ 2) * d = max 1 ‖mb‖ * B by rw [hB]; ring]
    exact le_mul_of_one_le_left hB0 (le_max_left _ _)
  · simp only [Nm, Prod.snd_sub]
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    rw [show max 1 ‖mb‖ * (12 * s * (M + s) ^ 2) * d = max 1 ‖mb‖ * B by rw [hB]; ring]
    exact mul_le_mul (le_max_right _ _) b2 (norm_nonneg _) (by positivity)

/-! ### Column bounds on `L × L` -/

theorem norm_le_of_cols (Mop : L × L →L[ℝ] L × L) {bbb bbr brb brr : ℝ}
    (h1 : ∀ j, ‖(Mop (e j, 0)).1‖ ≤ bbb) (h2 : ∀ j, ‖(Mop (0, e j)).1‖ ≤ bbr)
    (h3 : ∀ j, ‖(Mop (e j, 0)).2‖ ≤ brb) (h4 : ∀ j, ‖(Mop (0, e j)).2‖ ≤ brr) (v : L × L) :
    ‖Mop v‖ ≤ max (bbb + bbr) (brb + brr) * ‖v‖ := by
  have hb1 : 0 ≤ bbb := (norm_nonneg _).trans (h1 0)
  have hb2 : 0 ≤ bbr := (norm_nonneg _).trans (h2 0)
  have hb3 : 0 ≤ brb := (norm_nonneg _).trans (h3 0)
  have hb4 : 0 ≤ brr := (norm_nonneg _).trans (h4 0)
  set inl := ContinuousLinearMap.inl ℝ L L
  set inr := ContinuousLinearMap.inr ℝ L L
  set fst := ContinuousLinearMap.fst ℝ L L
  set snd := ContinuousLinearMap.snd ℝ L L
  have c1 := opNorm_le_of_basis (fst.comp (Mop.comp inl)) bbb (fun j => h1 j) v.1
  have c2 := opNorm_le_of_basis (fst.comp (Mop.comp inr)) bbr (fun j => h2 j) v.2
  have c3 := opNorm_le_of_basis (snd.comp (Mop.comp inl)) brb (fun j => h3 j) v.1
  have c4 := opNorm_le_of_basis (snd.comp (Mop.comp inr)) brr (fun j => h4 j) v.2
  have hv : Mop v = Mop (v.1, 0) + Mop (0, v.2) := by
    rw [← map_add]; simp
  have n1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have n2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  rw [norm_prod_le_iff, hv]
  constructor
  · rw [Prod.fst_add]
    refine (norm_add_le _ _).trans ?_
    change ‖(fst.comp (Mop.comp inl)) v.1‖ + ‖(fst.comp (Mop.comp inr)) v.2‖ ≤ _
    calc _ ≤ bbb * ‖v.1‖ + bbr * ‖v.2‖ := add_le_add c1 c2
      _ ≤ bbb * ‖v‖ + bbr * ‖v‖ := by gcongr
      _ ≤ max (bbb + bbr) (brb + brr) * ‖v‖ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [Prod.snd_add]
    refine (norm_add_le _ _).trans ?_
    change ‖(snd.comp (Mop.comp inl)) v.1‖ + ‖(snd.comp (Mop.comp inr)) v.2‖ ≤ _
    calc _ ≤ brb * ‖v.1‖ + brr * ‖v.2‖ := add_le_add c3 c4
      _ ≤ brb * ‖v‖ + brr * ‖v‖ := by gcongr
      _ ≤ max (bbb + bbr) (brb + brr) * ‖v‖ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- A column bound for an operator into `L × L` (used for `‖A‖`). -/
theorem norm_le_of_cols' (Mop : L × L →L[ℝ] L × L) {ab ar : ℝ}
    (h1 : ∀ j, ‖Mop (e j, 0)‖ ≤ ab) (h2 : ∀ j, ‖Mop (0, e j)‖ ≤ ar) (v : L × L) :
    ‖Mop v‖ ≤ (ab + ar) * ‖v‖ := by
  set inl := ContinuousLinearMap.inl ℝ L L
  set inr := ContinuousLinearMap.inr ℝ L L
  have c1 := opNorm_le_of_basis (Mop.comp inl) ab (fun j => h1 j) v.1
  have c2 := opNorm_le_of_basis (Mop.comp inr) ar (fun j => h2 j) v.2
  have ha : 0 ≤ ab := (norm_nonneg _).trans (h1 0)
  have hr : 0 ≤ ar := (norm_nonneg _).trans (h2 0)
  have hv : Mop v = Mop (v.1, 0) + Mop (0, v.2) := by
    rw [← map_add]; simp
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  change ‖(Mop.comp inl) v.1‖ + ‖(Mop.comp inr) v.2‖ ≤ _
  calc _ ≤ ab * ‖v.1‖ + ar * ‖v.2‖ := add_le_add c1 c2
    _ ≤ ab * ‖v‖ + ar * ‖v‖ := by gcongr <;> [exact norm_fst_le v; exact norm_snd_le v]
    _ = (ab + ar) * ‖v‖ := by ring

/-! ### The approximate inverse -/

/-- The coordinate functional. -/
noncomputable def coordL (j : ℤ) : L →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => a j
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
    1 (fun a => by rw [one_mul]; exact abs_apply_le a j)

theorem coordL_apply (j : ℤ) (a : L) : coordL j a = a j := rfl

theorem coordL_e (j k : ℤ) : coordL j (e k) = if j = k then 1 else 0 := by
  rw [coordL_apply, e_apply]

/-- Rank-one columns placed at indices `j, j+1, …`, reading coordinates through `sel`. -/
noncomputable def headOp (sel : L × L →L[ℝ] L) : ℤ → List (L × L) → (L × L →L[ℝ] L × L)
  | _, [] => 0
  | j, w :: ws => ((coordL j).comp sel).smulRight w + headOp sel (j + 1) ws

theorem headOp_lt (sel : L × L →L[ℝ] L) {k : ℤ} (x : L × L) (hx : sel x = e k) :
    ∀ (j : ℤ) (ws : List (L × L)), k < j → headOp sel j ws x = 0 := by
  intro j ws hk
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih =>
    simp only [headOp, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hx, coordL_e]
    rw [ite_eq_right (by omega), zero_smul, zero_add, ih (j + 1) (by omega)]

theorem headOp_ge (sel : L × L →L[ℝ] L) {k : ℤ} (x : L × L) (hx : sel x = e k) :
    ∀ (j : ℤ) (ws : List (L × L)), j + ws.length ≤ k → headOp sel j ws x = 0 := by
  intro j ws hk
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hk
    push_cast at hk
    simp only [headOp, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hx, coordL_e]
    rw [ite_eq_right (by omega), zero_smul, zero_add, ih (j + 1) (by omega)]

theorem headOp_self (sel : L × L →L[ℝ] L) {k : ℤ} (x : L × L) (hx : sel x = e k)
    (w : L × L) (ws : List (L × L)) : headOp sel k (w :: ws) x = w := by
  simp only [headOp, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, hx, coordL_e, ite_true, one_smul]
  rw [headOp_lt sel x hx (k + 1) ws (by omega), add_zero]

theorem headOp_succ (sel : L × L →L[ℝ] L) {k : ℤ} (x : L × L) (hx : sel x = e k)
    (j : ℤ) (hj : j ≠ k) (w : L × L) (ws : List (L × L)) :
    headOp sel j (w :: ws) x = headOp sel (j + 1) ws x := by
  simp only [headOp, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, hx, coordL_e]
  rw [ite_eq_right hj, zero_smul, zero_add]

theorem headOp_zero_sel (sel : L × L →L[ℝ] L) (x : L × L) (hx : sel x = 0) :
    ∀ (j : ℤ) (ws : List (L × L)), headOp sel j ws x = 0 := by
  intro j ws
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih =>
    simp only [headOp, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hx, map_zero, zero_smul, zero_add, ih]

/-- The tail projection `|k| > N`. -/
noncomputable def tailP (N : ℕ) : L →L[ℝ] L :=
  dm (fun k => if k.natAbs ≤ N then 0 else 1) (fun k => by split_ifs <;> norm_num)

theorem tailP_e (N : ℕ) (k : ℤ) : tailP N (e k) = if k.natAbs ≤ N then 0 else e k := by
  unfold tailP
  rw [dm_e]
  split_ifs <;> simp

/-- The approximate inverse: head columns for `b` and for `ρ` (indices `-N … N`), and the
diagonal `(1, τ)` on the tail. -/
noncomputable def Aop (N : ℕ) (τ : ℝ) (colsB colsR : List (L × L)) : L × L →L[ℝ] L × L :=
  headOp (ContinuousLinearMap.fst ℝ L L) (-(N : ℤ)) colsB +
    headOp (ContinuousLinearMap.snd ℝ L L) (-(N : ℤ)) colsR +
    ((tailP N).comp (ContinuousLinearMap.fst ℝ L L)).prod
      (τ • (tailP N).comp (ContinuousLinearMap.snd ℝ L L))

theorem Aop_tail_b (N : ℕ) (τ : ℝ) (colsB colsR : List (L × L))
    (hB : colsB.length = 2 * N + 1) {j : ℤ} (hj : N < j.natAbs) :
    Aop N τ colsB colsR (e j, 0) = (e j, 0) := by
  have hj' : j < -(N : ℤ) ∨ (N : ℤ) < j := by omega
  unfold Aop
  simp only [add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.smul_apply, map_zero, smul_zero, tailP_e]
  rw [ite_eq_right (by omega)]
  rw [headOp_zero_sel _ (e j, 0) (by simp) _ colsR, add_zero]
  rcases hj' with h | h
  · rw [headOp_lt _ (k := j) (e j, 0) (by simp) _ colsB h, zero_add]
  · rw [headOp_ge _ (k := j) (e j, 0) (by simp) _ colsB (by rw [hB]; push_cast; omega), zero_add]

theorem Aop_tail_r (N : ℕ) (τ : ℝ) (colsB colsR : List (L × L))
    (hR : colsR.length = 2 * N + 1) {j : ℤ} (hj : N < j.natAbs) :
    Aop N τ colsB colsR (0, e j) = (0, τ • e j) := by
  have hj' : j < -(N : ℤ) ∨ (N : ℤ) < j := by omega
  unfold Aop
  simp only [add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.smul_apply, map_zero, tailP_e]
  rw [ite_eq_right (by omega)]
  rw [headOp_zero_sel _ (0, e j) (by simp) _ colsB, zero_add]
  rcases hj' with h | h
  · rw [headOp_lt _ (k := j) (0, e j) (by simp) _ colsR h, zero_add]
  · rw [headOp_ge _ (k := j) (0, e j) (by simp) _ colsR (by rw [hR]; push_cast; omega), zero_add]

/-- On the head, `A (e k, 0)` is the column of `colsB` at position `k + N`. -/
theorem Aop_head_b (N : ℕ) (τ : ℝ) (colsB colsR : List (L × L)) {k : ℤ} (hk : k.natAbs ≤ N) :
    Aop N τ colsB colsR (e k, 0) = headOp (ContinuousLinearMap.fst ℝ L L) (-(N : ℤ)) colsB
      (e k, 0) := by
  unfold Aop
  simp only [add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.smul_apply, map_zero, smul_zero, tailP_e]
  rw [ite_eq_left hk, headOp_zero_sel _ (e k, 0) (by simp) _ colsR, add_zero]
  simp

theorem Aop_head_r (N : ℕ) (τ : ℝ) (colsB colsR : List (L × L)) {k : ℤ} (hk : k.natAbs ≤ N) :
    Aop N τ colsB colsR (0, e k) = headOp (ContinuousLinearMap.snd ℝ L L) (-(N : ℤ)) colsR
      (0, e k) := by
  unfold Aop
  simp only [add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.smul_apply, map_zero, tailP_e]
  rw [ite_eq_left hk, headOp_zero_sel _ (0, e k) (by simp) _ colsB, zero_add]
  simp

end FigureEight
