import UnilluminableRooms.UnilluminableRoomsWalk

/-!
# Unilluminable rooms: soundness of the search

If `explore` returns `true` from the start `s` and the table is certified, then every `Good`
closed walk starting at `s` passes the final check `srcCheck`.
-/

namespace UnilluminableRooms

/-! ### Codes -/

/-- Coordinates in `[-30, 30]`. -/
def InR (p : Pt) : Prop := -30 ≤ p.1 ∧ p.1 ≤ 30 ∧ -30 ≤ p.2 ∧ p.2 ≤ 30

/-- The code of a unit step. -/
def addOf (d : Pt) : ℕ := ((d.1 + 1) * 64 + (d.2 + 1)).toNat

theorem enc_div (p : Pt) (h : InR p) : enc p / 64 = (p.1 + 32).toNat := by
  unfold enc InR at *; omega

theorem enc_mod (p : Pt) (h : InR p) : enc p % 64 = (p.2 + 32).toNat := by
  unfold enc InR at *; omega

theorem dec_enc {p : Pt} (h : InR p) : dec (enc p) = p := by
  obtain ⟨x, y⟩ := p
  unfold dec enc InR at *
  simp only [Prod.mk.injEq]
  omega

theorem enc_inj {p q : Pt} (hp : InR p) (hq : InR q) (h : enc p = enc q) : p = q := by
  rw [← dec_enc hp, ← dec_enc hq, h]

theorem enc_lt_iff {p q : Pt} (hp : InR p) (hq : InR q) :
    enc p < enc q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  unfold enc InR at *; omega

theorem enc_step {p q : Pt} (hs : IsStep p q) (hp : InR p) (hq : InR q) :
    enc q = enc p + addOf (q - p) - 65 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  unfold enc addOf InR at *
  simp only [Prod.mk_sub_mk] at *
  have hd : -1 ≤ x' - x ∧ x' - x ≤ 1 ∧ -1 ≤ y' - y ∧ y' - y ≤ 1 := by unfold IsStep at hs; omega
  omega

theorem step_bounds {p q : Pt} (hs : IsStep p q) :
    -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1 ∧
      ¬ (q.1 - p.1 = 0 ∧ q.2 - p.2 = 0) := by
  unfold IsStep at hs; omega

theorem addOf_mem {p q : Pt} (hs : IsStep p q) : addOf (q - p) ∈ adds := by
  unfold addOf IsStep at *
  simp only [Prod.fst_sub, Prod.snd_sub, adds, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem addOf_eq_iff {p q p' q' : Pt} (hs : IsStep p q) (hs' : IsStep p' q') :
    addOf (q - p) = addOf (q' - p') ↔ q - p = q' - p' := by
  have h1 := step_bounds hs
  have h2 := step_bounds hs'
  unfold addOf
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]
  omega

theorem addOf_rev_iff {p q r : Pt} (hs : IsStep p q) (hs' : IsStep q r) :
    addOf (r - q) + addOf (q - p) = 130 ↔ r = p := by
  have h1 := step_bounds hs
  have h2 := step_bounds hs'
  unfold addOf
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]
  omega

theorem diagN_addOf {p q : Pt} (hs : IsStep p q) :
    diagN (addOf (q - p)) = true ↔ (q.1 - p.1 ≠ 0 ∧ q.2 - p.2 ≠ 0) := by
  unfold diagN addOf IsStep at *
  simp only [Prod.fst_sub, Prod.snd_sub, Bool.and_eq_true, bne_iff_ne, ne_eq]
  omega

theorem abOK_enc {p : Pt} (hp : InR p) : abOK (enc p) = true ↔ (p.1 + p.2) % 2 = 0 := by
  unfold abOK enc InR at *
  simp only [beq_iff_eq]
  omega

theorem isAN_enc {p : Pt} (hp : InR p) : isAN (enc p) = true ↔ IsAPoint p := by
  unfold isAN enc InR IsAPoint at *
  simp only [Bool.and_eq_true, beq_iff_eq, Int.even_iff]
  omega

theorem chebN_enc {p q : Pt} (hp : InR p) (hq : InR q) : chebN (enc p) (enc q) = chebZ p q := by
  unfold chebN absd chebZ enc InR at *
  omega

/-! ### Visited masks and paths -/

/-- Bit mask of the vertices `w 0, …, w m`. -/
def visOf (w : ℕ → Pt) : ℕ → ℕ
  | 0 => 1 <<< enc (w 0)
  | m + 1 => visOf w m ||| (1 <<< enc (w (m + 1)))

/-- Codes of the vertices `w m, …, w 0`. -/
def pathOf (w : ℕ → Pt) : ℕ → List ℕ
  | 0 => [enc (w 0)]
  | m + 1 => enc (w (m + 1)) :: pathOf w m

theorem testBit_visOf (w : ℕ → Pt) (m k : ℕ) :
    Nat.testBit (visOf w m) k = true ↔ ∃ j ≤ m, enc (w j) = k := by
  induction m with
  | zero =>
    simp only [visOf, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, nonpos_iff_eq_zero,
      exists_eq_left]
  | succ m ih =>
    simp only [visOf, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨m + 1, le_rfl, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_ge j (m + 1) with h' | h'
      · exact Or.inl ⟨j, by omega, h⟩
      · have : j = m + 1 := by omega
        subst this; exact Or.inr h

theorem pathOf_map_dec (w : ℕ → Pt) (hR : ∀ k, InR (w k)) (m : ℕ) :
    ((pathOf w m).map dec).reverse = (List.range (m + 1)).map w := by
  induction m with
  | zero => simp [pathOf, dec_enc (hR 0)]
  | succ m ih =>
    rw [pathOf, List.map_cons, List.reverse_cons, ih, dec_enc (hR _)]
    simp [List.range_succ]

/-! ### The table -/

theorem phiOK_apply {T s : ℕ} (hT : phiOK T s = true) (hs1 : 14 ≤ s / 64) (hs2 : 14 ≤ s % 64)
    (hs3 : s % 64 + 14 < 64) {q a e : ℕ} (ha : a ∈ adds) (he : e ∈ adds) (hb : inBox s q = true)
    (hq : q ≠ s) (h1 : ¬ (diagN e = true ∧ abOK q = false)) (h2 : e + a ≠ 130)
    (h3 : ¬ (e = a ∧ isAN q = false)) :
    phiN T s q a ≤ (bif e == a then 0 else 1) +
      (bif q + e - 65 == s then 0 else phiN T s (q + e - 65) e) := by
  have c1 : (q == s) = false := by simpa using hq
  have c2 : (diagN e && !abOK q) = false := by
    cases hd : diagN e <;> cases hab : abOK q <;> simp_all
  have c3 : (e + a == 130) = false := by simpa using h2
  have c4 : (e == a && !isAN q) = false := by
    by_cases hea : e = a
    · cases hA : isAN q <;> simp_all
    · simp [hea]
  unfold inBox at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hq' : (s / 64 + (q / 64 + 14 - s / 64) - 14) * 64 + (s % 64 + (q % 64 + 14 - s % 64) - 14)
      = q := by omega
  unfold phiOK at hT
  rw [List.all_eq_true] at hT
  have h5 := hT (q / 64 + 14 - s / 64) (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h5
  have h6 := h5 (q % 64 + 14 - s % 64) (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h6
  have h7 := h6 a ha
  rw [List.all_eq_true] at h7
  have h8 := h7 e he
  rw [hq', c1, cond_false, c2, cond_false, c3, cond_false, c4, cond_false,
    decide_eq_true_eq] at h8
  exact h8

/-! ### Soundness -/

section Sound

variable {w : ℕ → Pt} {b : ℕ} (hg : Good w b)
include hg

theorem Good.inR (k : ℕ) : InR (w k) := by
  have := hg.coords k; unfold InR; omega

theorem Good.wb : w b = w 0 := by simpa using hg.per 0

theorem Good.s_bounds : 14 ≤ enc (w 0) / 64 ∧ 14 ≤ enc (w 0) % 64 ∧ enc (w 0) % 64 + 14 < 64 := by
  have := hg.start
  rw [enc_div _ (hg.inR 0), enc_mod _ (hg.inR 0)]
  omega

/-- The code of the step leaving `w k`. -/
def stepCode (w : ℕ → Pt) (k : ℕ) : ℕ := addOf (w (k + 1) - w k)

theorem Good.code_next (k : ℕ) : enc (w k) + stepCode w k - 65 = enc (w (k + 1)) :=
  (enc_step (hg.step k) (hg.inR k) (hg.inR (k + 1))).symm

theorem Good.stepCode_eq_iff {k : ℕ} (hk : 1 ≤ k) :
    stepCode w k = stepCode w (k - 1) ↔ ¬ TurnAt w k := by
  unfold stepCode TurnAt
  have e : k - 1 + 1 = k := by omega
  rw [e, addOf_eq_iff (hg.step k) (by simpa [e] using hg.step (k - 1)), not_not]

theorem Good.diag_ok (k : ℕ) : ¬ (diagN (stepCode w k) = true ∧ abOK (enc (w k)) = false) := by
  rintro ⟨h1, h2⟩
  have hs := hg.step k
  rw [stepCode, diagN_addOf hs] at h1
  have : abOK (enc (w k)) = true := by
    rw [abOK_enc (hg.inR k)]; unfold IsStep at hs; omega
  rw [this] at h2; exact Bool.noConfusion h2

theorem Good.no_rev {k : ℕ} (hk : 1 ≤ k) (hk' : k < b) :
    stepCode w k + stepCode w (k - 1) ≠ 130 := by
  have e : k - 1 + 1 = k := by omega
  have hs0 : IsStep (w (k - 1)) (w k) := by simpa [e] using hg.step (k - 1)
  have hst : stepCode w (k - 1) = addOf (w k - w (k - 1)) := by simp [stepCode, e]
  rw [hst, stepCode]
  intro h0
  have h := (addOf_rev_iff hs0 (hg.step k)).1 h0
  rcases Nat.lt_or_ge (k + 1) b with h' | h'
  · have := hg.inj _ _ h' (by omega) h; omega
  · have hkb : k + 1 = b := by omega
    rw [hkb, hg.wb] at h
    have := hg.inj _ _ (by omega) (by omega) h
    have := hg.b3; omega

theorem Good.straight_ok {k : ℕ} (hk : 1 ≤ k) :
    ¬ (stepCode w k = stepCode w (k - 1) ∧ isAN (enc (w k)) = false) := by
  rintro ⟨h1, h2⟩
  have hA := hg.straight_A hk ((hg.stepCode_eq_iff hk).1 h1)
  rw [← isAN_enc (hg.inR k)] at hA
  rw [hA] at h2; exact Bool.noConfusion h2

theorem Good.ne_start {k : ℕ} (hk : 1 ≤ k) (hk' : k < b) : enc (w k) ≠ enc (w 0) := by
  intro h
  have := hg.inj _ _ hk' (by have := hg.b3; omega) (enc_inj (hg.inR k) (hg.inR 0) h)
  omega

omit hg in
theorem cond_beq_eq (x y : ℕ) : (bif x == y then 0 else 1) = if x = y then 0 else 1 := by
  by_cases h : x = y <;> simp [h]

omit hg in
theorem tsum_zero' (w : ℕ → Pt) (a : ℕ) : tsum w a 0 = 0 := by simp [tsum]

/-- One step of the table check along the walk. -/
theorem Good.phi_step {T : ℕ} (hT : phiOK T (enc (w 0)) = true) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j < b) :
    phiN T (enc (w 0)) (enc (w j)) (stepCode w (j - 1)) ≤ (if TurnAt w j then 1 else 0) +
      (if j + 1 = b then 0 else phiN T (enc (w 0)) (enc (w (j + 1))) (stepCode w j)) := by
  have hsb := hg.s_bounds
  by_cases hbox : inBox (enc (w 0)) (enc (w j)) = true
  · have hA := phiOK_apply (q := enc (w j)) (a := stepCode w (j - 1)) (e := stepCode w j) hT
      hsb.1 hsb.2.1 hsb.2.2 (addOf_mem (hg.step (j - 1))) (addOf_mem (hg.step j)) hbox
      (hg.ne_start h1 hj) (hg.diag_ok j) (hg.no_rev h1 hj) (hg.straight_ok h1)
    rw [hg.code_next j, cond_beq_eq] at hA
    have key : (if stepCode w j = stepCode w (j - 1) then 0 else 1) =
        (if TurnAt w j then 1 else 0) := by
      by_cases ht : TurnAt w j
      · rw [if_pos ht, if_neg (fun h => (hg.stepCode_eq_iff h1).1 h ht)]
      · rw [if_neg ht, if_pos ((hg.stepCode_eq_iff h1).2 ht)]
    rw [key] at hA
    by_cases hjb : j + 1 = b
    · have he : enc (w (j + 1)) = enc (w 0) := by rw [hjb, hg.wb]
      rw [he, beq_self_eq_true, cond_true] at hA
      rw [if_pos hjb]; exact hA
    · have hne : (enc (w (j + 1)) == enc (w 0)) = false := by
        simpa using hg.ne_start (k := j + 1) (by omega) (by omega)
      rw [hne, cond_false] at hA
      rw [if_neg hjb]; exact hA
  · unfold phiN; simp only [Bool.not_eq_true] at hbox; rw [hbox, cond_false]; exact Nat.zero_le _

/-- The table prune is sound: `φ` at a vertex is at most the number of turns still to come. -/
theorem Good.phi_le {T : ℕ} (hT : phiOK T (enc (w 0)) = true) :
    ∀ d j, j + d + 1 = b → 1 ≤ j →
      phiN T (enc (w 0)) (enc (w j)) (stepCode w (j - 1)) ≤ tsum w j (b - j) := by
  intro d
  induction d with
  | zero =>
    intro j hj h1
    have := hg.phi_step hT h1 (by omega)
    rw [if_pos (show j + 1 = b by omega)] at this
    rw [show b - j = 0 + 1 by omega, tsum_succ', tsum_zero']; omega
  | succ d ih =>
    intro j hj h1
    have := hg.phi_step hT h1 (by omega)
    rw [if_neg (show ¬ j + 1 = b by omega)] at this
    have ih' := ih (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at ih'
    rw [show b - j = (b - (j + 1)) + 1 by omega, tsum_succ']; omega

theorem Good.inc_eq {m pv : ℕ} (hpv : 1 ≤ m → pv = stepCode w (m - 1)) :
    tsum w 1 (m - 1) + (bif m != 0 && stepCode w m != pv then 1 else 0) = tsum w 1 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [tsum_zero']
  · have e : tsum w 1 m = tsum w 1 (m - 1) + tsum w (1 + (m - 1)) 1 := by
      rw [← tsum_add]; congr 1; omega
    rw [e, show 1 + (m - 1) = m by omega, tsum_succ', tsum_zero', hpv hm]
    have hm0 : (m != 0) = true := by simp; omega
    rw [hm0, Bool.true_and]
    by_cases ht : TurnAt w m
    · have : (stepCode w m != stepCode w (m - 1)) = true := by
        simpa using fun h => (hg.stepCode_eq_iff hm).1 h ht
      rw [this, if_pos ht]; rfl
    · have : (stepCode w m != stepCode w (m - 1)) = false := by
        simpa using (hg.stepCode_eq_iff hm).2 ht
      rw [this, if_neg ht]; rfl

theorem Good.tsum_le_turns {m : ℕ} (hm : m ≤ b) : tsum w 1 m ≤ 9 :=
  (tsum_mono w 1 m b hm).trans hg.turns

/-- The turn at the start vertex, read through the codes of the last and first steps. -/
theorem Good.last_eq_first_iff : stepCode w (b - 1) = stepCode w 0 ↔ ¬ TurnAt w b := by
  have hb := hg.b3
  have h0 : stepCode w b = stepCode w 0 := by
    unfold stepCode; rw [hg.wb, show b + 1 = 1 + b by ring, hg.per 1]
  rw [← hg.stepCode_eq_iff (by omega), h0, eq_comm]

/-- One step of the search, followed along the walk. -/
theorem Good.stepDir_sound {T : ℕ} (hT : phiOK T (enc (w 0)) = true)
    (ih : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool) {m pv fd : ℕ} (hmb : m < b)
    (hpv : 1 ≤ m → pv = stepCode w (m - 1)) (hfd : 1 ≤ m → fd = stepCode w 0)
    (hih : m + 1 < b → ih (enc (w 0)) (enc (w (m + 1))) (stepCode w m) (stepCode w 0)
      (visOf w (m + 1)) (pathOf w (m + 1)) (tsum w 1 m) (m + 1) = true →
      srcCheck ((List.range b).map w) = true)
    (h : stepDir 9 T ih (enc (w 0)) (enc (w m)) pv fd (visOf w m) (pathOf w m)
      (tsum w 1 (m - 1)) m (stepCode w m) = true) :
    srcCheck ((List.range b).map w) = true := by
  have hb3 := hg.b3
  unfold stepDir at h
  rw [hg.code_next m, hg.inc_eq hpv] at h
  have hfd' : (bif m == 0 then stepCode w m else fd) = stepCode w 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · have : (m == 0) = false := by simp; omega
      rw [this, cond_false, hfd hm]
  rw [hfd'] at h
  have g1 : (diagN (stepCode w m) && !abOK (enc (w m))) = false :=
    Bool.eq_false_iff.2 fun h' => hg.diag_ok m (by simpa using h')
  have g2 : (m != 0 && !isAN (enc (w m)) && stepCode w m == pv) = false := by
    refine Bool.eq_false_iff.2 fun h' => ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq] at h'
    obtain ⟨⟨hm, hA⟩, he⟩ := h'
    exact hg.straight_ok (k := m) (by omega) ⟨by rw [he, hpv (by omega)], hA⟩
  have g3 : decide (9 < tsum w 1 m) = false := by
    simpa using hg.tsum_le_turns hmb.le
  rw [g1, cond_false, g2, cond_false, g3, cond_false] at h
  by_cases hm1 : m + 1 = b
  · -- closing the walk
    have g4 : (enc (w (m + 1)) == enc (w 0)) = true := by rw [hm1, hg.wb]; simp
    have g5 : decide (m + 1 < 3) = false := by simp; omega
    have hm' : m = b - 1 := by omega
    have g6 : (!isAN (enc (w 0)) && stepCode w m == stepCode w 0) = false := by
      refine Bool.eq_false_iff.2 fun h' => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h'
      obtain ⟨hA, he⟩ := h'
      rw [hm'] at he
      have hnA : ¬ IsAPoint (w b) := by
        rw [hg.wb, ← isAN_enc (hg.inR 0), hA]; simp
      exact (hg.last_eq_first_iff.1 he) (hg.corner b (by omega) hnA)
    have g7 : decide (9 < tsum w 1 m + (bif stepCode w m == stepCode w 0 then 0 else 1)) =
        false := by
      have e : tsum w 1 b = tsum w 1 m + tsum w (1 + m) 1 := by rw [← tsum_add]; congr 1; omega
      rw [tsum_succ', tsum_zero', show 1 + m = b by omega] at e
      have := hg.turns
      rw [cond_beq_eq]
      rw [hm'] at e ⊢
      by_cases ht : TurnAt w b
      · rw [if_pos ht] at e; rw [if_neg (fun h => hg.last_eq_first_iff.1 h ht)]; simp; omega
      · rw [if_neg ht] at e; rw [if_pos (hg.last_eq_first_iff.2 ht)]; simp; omega
    rw [g4, cond_true, g5, cond_false, g6, cond_false, g7, cond_false,
      pathOf_map_dec w hg.inR, hm1] at h
    exact h
  · have hlt : m + 1 < b := by omega
    have g4 : (enc (w (m + 1)) == enc (w 0)) = false := by
      simpa using hg.ne_start (k := m + 1) (by omega) hlt
    have g5 : decide (enc (w (m + 1)) < enc (w 0)) = false := by
      rw [decide_eq_false_iff_not, enc_lt_iff (hg.inR _) (hg.inR _)]
      have := hg.lexmin (m + 1) hlt
      omega
    have g6 : Nat.testBit (visOf w m) (enc (w (m + 1))) = false := by
      refine Bool.eq_false_iff.2 fun h' => ?_
      obtain ⟨j, hj, he⟩ := (testBit_visOf w m _).1 h'
      have := hg.inj _ _ (by omega) hlt (enc_inj (hg.inR _) (hg.inR _) he)
      omega
    have g7 : decide (9 < tsum w 1 m + chebN (enc (w (m + 1))) (enc (w 0)) / 2) = false := by
      rw [chebN_enc (hg.inR _) (hg.inR _)]
      simpa using hg.cheb_prune hlt
    have g8 : decide (9 < tsum w 1 m + phiN T (enc (w 0)) (enc (w (m + 1))) (stepCode w m)) =
        false := by
      have h1 := hg.phi_le hT (b - m - 2) (m + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      have e : tsum w 1 b = tsum w 1 m + tsum w (1 + m) (b - m) := by
        rw [← tsum_add]; congr 1; omega
      have h2 := tsum_mono w (1 + m) (b - (m + 1)) (b - m) (by omega)
      rw [show 1 + m = m + 1 by ring] at e h2
      have := hg.turns
      simp only [decide_eq_false_iff_not, not_lt]; omega
    rw [g4, cond_false, g5, cond_false, g6, cond_false, g7, cond_false, g8, cond_false] at h
    exact hih hlt h

/-- The search, followed along the walk from step `m`. -/
theorem Good.explore_sound {T : ℕ} (hT : phiOK T (enc (w 0)) = true) :
    ∀ fuel m pv fd, m < b → b ≤ m + fuel →
      (1 ≤ m → pv = stepCode w (m - 1)) → (1 ≤ m → fd = stepCode w 0) →
      explore 9 T fuel (enc (w 0)) (enc (w m)) pv fd (visOf w m) (pathOf w m)
        (tsum w 1 (m - 1)) m = true →
      srcCheck ((List.range b).map w) = true := by
  intro fuel
  induction fuel with
  | zero => intro m pv fd hm hf; omega
  | succ fuel ih =>
    intro m pv fd hm hf hpv hfd h
    simp only [explore, List.all_eq_true] at h
    refine hg.stepDir_sound hT _ hm hpv hfd ?_ (h _ (addOf_mem (hg.step m)))
    intro hlt h'
    exact ih (m + 1) _ _ hlt (by omega) (fun _ => rfl) (fun _ => rfl) h'

/-- The search from the start vertex, in the form the kernel checks it. -/
theorem Good.root_sound {T fuel : ℕ} (hT : phiOK T (enc (w 0)) = true) (hf : b ≤ fuel + 1)
    (h : adds.all (stepDir 9 T (explore 9 T fuel) (enc (w 0)) (enc (w 0)) 0 0
      (1 <<< enc (w 0)) [enc (w 0)] 0 0) = true) :
    srcCheck ((List.range b).map w) = true :=
  hg.explore_sound hT (fuel + 1) 0 0 0 (by have := hg.b3; omega) (by omega)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (by simpa [explore, visOf, pathOf, tsum_zero'] using h)

end Sound

end UnilluminableRooms
