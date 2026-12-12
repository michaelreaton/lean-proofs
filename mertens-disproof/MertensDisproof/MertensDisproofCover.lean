module

public import MertensDisproof.MertensDisproofLocal

@[expose] public section

/-!
# Covering a stretch of the critical line

`coarseChk` computes the enclosure of zeta on a disc centred on the critical line and checks a
list of items covering a real segment of the disc: *clear* items, on which the enclosure shows
that zeta has no zero, and *holes*, on which it shows that zeta is injective.
-/

namespace MertensDisproof

open Complex Metric Set

/-- The function `v ↦ ζ(1/2 + i Tn/Td + i v / R)`. -/
noncomputable def cellF (Tn Td R : ℕ) (v : ℂ) : ℂ := riemannZeta (sv (cellS0 Tn Td) R v)

/-- What `zetaTM` certifies. -/
structure Encl (D R Tn Td : ℕ) (cs : List GI) (E : ℕ) : Prop where
  hD : 0 < D
  hR : 0 < R
  ne1 : ∀ v : ℂ, ‖v‖ ≤ 1 → sv (cellS0 Tn Td) R v ≠ 1
  tm : TM cs E (fun v => (D : ℂ) * cellF Tn Td R v)

theorem Encl.hasDerivAt {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (h : Encl D R Tn Td cs E) {v : ℂ}
    (hv : ‖v‖ ≤ 1) :
    HasDerivAt (fun w => (D : ℂ) * cellF Tn Td R w)
      ((D : ℂ) * (deriv riemannZeta (sv (cellS0 Tn Td) R v) * (I / (R : ℂ)))) v :=
  hasDerivAt_zeta_sv (h.ne1 v hv) D

theorem Encl.diff {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (h : Encl D R Tn Td cs E) :
    ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ (fun w => (D : ℂ) * cellF Tn Td R w) v :=
  fun _ hv => (h.hasDerivAt hv).differentiableAt

/-! ### Items -/

theorem norm_intCast_div_natCast (Mn : ℤ) (Q : ℕ) :
    ‖(Mn : ℂ) / (Q : ℂ)‖ = (Mn.natAbs : ℝ) / Q := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, Nat.cast_natAbs, Int.cast_abs]

/-- Points of the disc of an item lie in the disc of radius `a / b`. -/
theorem item_dom {a b Q : ℕ} (hQ : 0 < Q) (hb : 0 < b) {Mn : ℤ} {hn : ℕ}
    (hdom : (Mn.natAbs + hn) * b ≤ a * Q) :
    ‖(Mn : ℂ) / (Q : ℂ)‖ ≤ (a : ℝ) / b ∧
      ∀ v : ℂ, ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q → ‖v‖ ≤ (a : ℝ) / b := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : ((Mn.natAbs : ℝ) + hn) * b ≤ a * Q := by exact_mod_cast hdom
  have hsum : (Mn.natAbs : ℝ) / Q + (hn : ℝ) / Q ≤ (a : ℝ) / b := by
    rw [← add_div, div_le_div_iff₀ hQr hbr]; exact hd
  have hn0 : (0 : ℝ) ≤ (hn : ℝ) / Q := by positivity
  refine ⟨?_, fun v hv => ?_⟩
  · rw [norm_intCast_div_natCast]; linarith
  · have := norm_add_le (v - (Mn : ℂ) / (Q : ℂ)) ((Mn : ℂ) / (Q : ℂ))
    rw [sub_add_cancel, norm_intCast_div_natCast] at this
    linarith

/-- A clear item: the enclosing polynomial stays away from `0` on the disc. -/
def clearChk (cs : List GI) (E a b Q B2 : ℕ) (Mn : ℤ) (hn : ℕ) : Bool :=
  decide ((Mn.natAbs + hn) * b ≤ a * Q ∧
    (E + (bev2 Mn Q cs).1.2) * Q * Q + (n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2) * hn * Q +
      B2 * hn * hn < nlow (bev2 Mn Q cs).1.1 * Q * Q)

theorem clearChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ} (hT : TM cs E f) (hQ : 0 < Q)
    (hb : 0 < b) (hab : a ≤ b) {Mn : ℤ} {hn : ℕ}
    (h : clearChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) {v : ℂ}
    (hv : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q) : f v ≠ 0 := by
  obtain ⟨hdom, hineq⟩ := of_decide_eq_true h
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨s1, s2⟩ := bev2_sound Mn hQ cs
  rw [pev3_fst] at s1
  have k1 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ ≤
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) := s2.norm_le
  have k2 : (nlow (bev2 Mn Q cs).1.1 : ℝ) - ((bev2 Mn Q cs).1.2 : ℝ) ≤
      ‖gpev cs ((Mn : ℂ) / (Q : ℂ))‖ := by
    have h1 := nlow_le (bev2 Mn Q cs).1.1
    have h2 : ‖gz (bev2 Mn Q cs).1.1‖ ≤ ‖gpev cs ((Mn : ℂ) / (Q : ℂ))‖ +
        ‖gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1‖ := by
      have := norm_sub_le (gpev cs ((Mn : ℂ) / (Q : ℂ)))
        (gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1)
      rwa [sub_sub_cancel] at this
    have h3 : ‖gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1‖ ≤
        ((bev2 Mn Q cs).1.2 : ℝ) := s1
    linarith
  refine zero_free_of_enclosure hT hb hab hm (hall v hv) hv ?_
  have hi : (((E : ℝ) + ((bev2 Mn Q cs).1.2 : ℝ)) * Q * Q +
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * hn * Q +
        ((maj3 a b cs).2.2 : ℝ) * hn * hn) < (nlow (bev2 Mn Q cs).1.1 : ℝ) * Q * Q := by
    exact_mod_cast hineq
  have hB : (0 : ℝ) ≤ ((maj3 a b cs).2.2 : ℝ) := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ (hn : ℝ) / Q := by positivity
  have step : (E : ℝ) + ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q) ≤
      (E : ℝ) + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q) := by
    have := mul_le_mul_of_nonneg_right k1 hh
    linarith
  refine lt_of_le_of_lt step (lt_of_lt_of_le ?_ k2)
  have hQQ : (0 : ℝ) < (Q : ℝ) * Q := by positivity
  rw [← mul_lt_mul_iff_of_pos_right hQQ]
  have e : ((E : ℝ) + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q)) * ((Q : ℝ) * Q) =
      (E : ℝ) * Q * Q + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * hn * Q +
        ((maj3 a b cs).2.2 : ℝ) * hn * hn := by
    field_simp
  rw [e]
  nlinarith

/-- A hole: the derivative of the enclosing polynomial dominates, so `f` is injective. -/
def holeChk (cs : List GI) (E a b Q B2 : ℕ) (Mn : ℤ) (hn : ℕ) : Bool :=
  decide (a < b ∧ (Mn.natAbs + hn) * b ≤ a * Q ∧
    E * b / (b - a) + 1 + (B2 * hn / Q + 1) + (bev2 Mn Q cs).2.2 < nlow (bev2 Mn Q cs).2.1)

theorem holeChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) (hQ : 0 < Q) {Mn : ℤ}
    {hn : ℕ} (h : holeChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) :
    InjOn f (closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q)) := by
  obtain ⟨hab, hdom, hineq⟩ := of_decide_eq_true h
  have hb : 0 < b := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨-, s2⟩ := bev2_sound Mn hQ cs
  have hball : ∀ v ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q), ‖v‖ ≤ (a : ℝ) / b := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    exact hall v hv
  have hle1 : (a : ℝ) / b ≤ 1 := (div_le_one hbr).mpr habr.le
  refine injOn_of_deriv_approx (c := pd1 cs ((Mn : ℂ) / (Q : ℂ)))
    (κ := (E : ℝ) * b / ((b : ℝ) - a) + ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q))
    (fun v hv => hf v ((hball v hv).trans hle1)) (fun v hv => ?_) ?_
  · have h1 := deriv_approx hf hT hab hm (hball v hv)
    have h2 : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q := by
      rwa [mem_closedBall, dist_eq_norm] at hv
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (maj3 a b cs).2.2)
    linarith
  · have k1 : (nlow (bev2 Mn Q cs).2.1 : ℝ) - ((bev2 Mn Q cs).2.2 : ℝ) ≤
        ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ := by
      have h1 := nlow_le (bev2 Mn Q cs).2.1
      have h2 : ‖gz (bev2 Mn Q cs).2.1‖ ≤ ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ +
          ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ := by
        have := norm_sub_le (pd1 cs ((Mn : ℂ) / (Q : ℂ)))
          (pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1)
        rwa [sub_sub_cancel] at this
      have h3 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ ≤
          ((bev2 Mn Q cs).2.2 : ℝ) := s2
      linarith
    refine lt_of_lt_of_le ?_ k1
    have hi : (((E * b / (b - a) + 1 + ((maj3 a b cs).2.2 * hn / Q + 1) +
        (bev2 Mn Q cs).2.2 : ℕ)) : ℝ) < (nlow (bev2 Mn Q cs).2.1 : ℝ) := by
      exact_mod_cast hineq
    have q1 := real_div_le_nat_div_succ (E * b) (by omega : 0 < b - a)
    have q2 := real_div_le_nat_div_succ ((maj3 a b cs).2.2 * hn) hQ
    have e1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
      rw [Nat.cast_sub hab.le]
    rw [e1] at q1
    have e2 : ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) =
        (((maj3 a b cs).2.2 * hn : ℕ) : ℝ) / Q := by push_cast; ring
    rw [e2]
    push_cast at hi q1 q2 ⊢
    linarith

/-! ### Covering an interval -/

/-- The right end reached by the items starting from `cur`. -/
def coverEnd : ℤ → List (ℤ × ℕ × Bool) → ℤ
  | cur, [] => cur
  | cur, it :: its =>
    if it.1 - (it.2.1 : ℤ) ≤ cur then coverEnd (max cur (it.1 + (it.2.1 : ℤ))) its
    else coverEnd cur its

theorem cover_sound (its : List (ℤ × ℕ × Bool)) :
    ∀ (lo : ℤ) (x : ℝ), (lo : ℝ) < x → x ≤ (coverEnd lo its : ℝ) →
      ∃ it ∈ its, |x - (it.1 : ℝ)| ≤ (it.2.1 : ℝ) := by
  induction its with
  | nil =>
    intro lo x h1 h2
    simp only [coverEnd] at h2
    linarith
  | cons it its ih =>
    intro lo x h1 h2
    unfold coverEnd at h2
    split_ifs at h2 with hc
    · by_cases hx : x ≤ (it.1 : ℝ) + (it.2.1 : ℝ)
      · refine ⟨it, List.mem_cons_self, ?_⟩
        have hc' : (it.1 : ℝ) - (it.2.1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hc
        rw [abs_le]; constructor <;> linarith
      · replace hx := not_le.mp hx
        have hmax : ((max lo (it.1 + (it.2.1 : ℤ)) : ℤ) : ℝ) < x := by
          rw [Int.cast_max]
          push_cast
          exact max_lt h1 hx
        obtain ⟨it', hmem, hit⟩ := ih _ x hmax h2
        exact ⟨it', List.mem_cons_of_mem _ hmem, hit⟩
    · obtain ⟨it', hmem, hit⟩ := ih lo x h1 h2
      exact ⟨it', List.mem_cons_of_mem _ hmem, hit⟩

def itemChk (cs : List GI) (E a b Q B2 : ℕ) (it : ℤ × ℕ × Bool) : Bool :=
  if it.2.2 then holeChk cs E a b Q B2 it.1 it.2.1 else clearChk cs E a b Q B2 it.1 it.2.1

/-- The items cover `[-W/Q, W/Q]` and each of them passes its check. -/
def coverChk (cs : List GI) (E a b Q W : ℕ) (its : List (ℤ × ℕ × Bool)) : Bool :=
  decide (0 < Q ∧ a < b) && its.all (itemChk cs E a b Q (maj3 a b cs).2.2) &&
    decide ((W : ℤ) ≤ coverEnd (-(W : ℤ) - 1) its)

theorem coverChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q W : ℕ}
    {its : List (ℤ × ℕ × Bool)} (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v)
    (hT : TM cs E f) (h : coverChk cs E a b Q W its = true) :
    (∀ x : ℝ, |x| * Q ≤ W → f (x : ℂ) = 0 →
        ∃ it ∈ its, it.2.2 = true ∧ |x * Q - (it.1 : ℝ)| ≤ (it.2.1 : ℝ)) ∧
      ∀ it ∈ its, it.2.2 = true →
        InjOn f (closedBall ((it.1 : ℂ) / (Q : ℂ)) ((it.2.1 : ℝ) / Q)) := by
  unfold coverChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hQ, hab⟩ := of_decide_eq_true h1
  have h3' : (W : ℤ) ≤ coverEnd (-(W : ℤ) - 1) its := of_decide_eq_true h3
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hall : ∀ it ∈ its, itemChk cs E a b Q (maj3 a b cs).2.2 it = true :=
    List.all_eq_true.mp h2
  refine ⟨fun x hx h0 => ?_, fun it hit hh => ?_⟩
  · have hx' := abs_le.mp (show |x * Q| ≤ (W : ℝ) by rwa [abs_mul, abs_of_pos hQr])
    have hlo : ((-(W : ℤ) - 1 : ℤ) : ℝ) < x * Q := by push_cast; linarith
    have hhi : x * Q ≤ (coverEnd (-(W : ℤ) - 1) its : ℝ) := by
      have : ((W : ℤ) : ℝ) ≤ (coverEnd (-(W : ℤ) - 1) its : ℝ) := by exact_mod_cast h3'
      push_cast at this; linarith
    obtain ⟨it, hmem, hit⟩ := cover_sound its _ _ hlo hhi
    refine ⟨it, hmem, ?_, hit⟩
    by_contra hnh
    have hchk := hall it hmem
    unfold itemChk at hchk
    rw [if_neg hnh] at hchk
    have hv : ‖(x : ℂ) - (it.1 : ℂ) / (Q : ℂ)‖ ≤ (it.2.1 : ℝ) / Q := by
      have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
      have e : (x : ℂ) - (it.1 : ℂ) / (Q : ℂ) = (((x * Q - (it.1 : ℝ)) / Q : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hQr]
      exact div_le_div_of_nonneg_right hit hQr.le
    exact clearChk_sound hT hQ (by omega) hab.le hchk hv h0
  · have hchk := hall it hit
    unfold itemChk at hchk
    rw [if_pos hh] at hchk
    exact holeChk_sound hf hT hQ hchk

/-! ### A coarse cell -/

/-- Parameters of a coarse cell. -/
structure CP where
  R : ℕ
  d : ℕ
  N : ℕ
  Tn : ℕ
  Td : ℕ
  K : ℕ
  ms : ℕ
  fuel : ℕ
  q : List GI
  a : ℕ
  b : ℕ
  Q : ℕ
  W : ℕ
  items : List (ℤ × ℕ × Bool)

def coarseChk (D : ℕ) (logs : List (ℕ × ℤ × ℕ)) (bs : List (ℤ × ℕ)) (bbn bbd M : ℕ) (c : CP) :
    Bool :=
  match zetaTM D c.R c.d c.N M c.Tn c.Td c.K c.ms c.fuel logs bs bbn bbd c.q with
  | none => false
  | some r => coverChk r.1 r.2 c.a c.b c.Q c.W c.items

/-- The critical-line point with ordinate `t`. -/
theorem rho_eq_sv (Tn Td : ℕ) {R : ℕ} (hR : 0 < R) (t : ℝ) :
    rho t = sv (cellS0 Tn Td) R (((t - (Tn : ℝ) / Td) * R : ℝ) : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  unfold rho sv cellS0
  push_cast
  field_simp
  ring

theorem coarseChk_sound {D : ℕ} {logs : List (ℕ × ℤ × ℕ)} {bs : List (ℤ × ℕ)} {bbn bbd M : ℕ}
    {c : CP} (hlogs : ∀ x ∈ logs, LogValid D x) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : coarseChk D logs bs bbn bbd M c = true) :
    0 < c.R ∧ 0 < c.Q ∧
    (∀ t : ℝ, |t - (c.Tn : ℝ) / c.Td| * (c.R * c.Q) ≤ c.W → riemannZeta (rho t) = 0 →
        ∃ it ∈ c.items, it.2.2 = true ∧
          |(t - (c.Tn : ℝ) / c.Td) * (c.R * c.Q) - (it.1 : ℝ)| ≤ (it.2.1 : ℝ)) ∧
      ∀ it ∈ c.items, it.2.2 = true →
        InjOn riemannZeta (closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q))) := by
  unfold coarseChk at h
  cases hz : zetaTM D c.R c.d c.N M c.Tn c.Td c.K c.ms c.fuel logs bs bbn bbd c.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    have hE : Encl D c.R c.Tn c.Td r.1 r.2 := ⟨hD, hR, hne, hT⟩
    have hQ : 0 < c.Q := by
      unfold coverChk at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact (of_decide_eq_true h.1.1).1
    obtain ⟨g1, g2⟩ := coverChk_sound hE.diff hE.tm h
    have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hRr : (0 : ℝ) < c.R := by exact_mod_cast hR
    have hQr : (0 : ℝ) < c.Q := by exact_mod_cast hQ
    have hRc : (c.R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    refine ⟨hR, hQ, fun t ht h0 => ?_, fun it hit hh => ?_⟩
    · have hx : |(t - (c.Tn : ℝ) / c.Td) * c.R| * c.Q ≤ c.W := by
        rw [abs_mul, abs_of_pos hRr, mul_assoc]; exact ht
      have hf0 : (D : ℂ) * cellF c.Tn c.Td c.R (((t - (c.Tn : ℝ) / c.Td) * c.R : ℝ) : ℂ) = 0 := by
        unfold cellF
        rw [← rho_eq_sv c.Tn c.Td hR t, h0, mul_zero]
      obtain ⟨it, hmem, hh, hit⟩ := g1 _ hx hf0
      refine ⟨it, hmem, hh, ?_⟩
      rwa [mul_assoc] at hit
    · have hinj := g2 it hit hh
      intro s1 hs1 s2 hs2 heq
      -- pull the two points back to the `v`-disc
      have key : ∀ s : ℂ, s ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q)) →
          (-I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td)) ∈
              closedBall ((it.1 : ℂ) / (c.Q : ℂ)) ((it.2.1 : ℝ) / c.Q) ∧
            sv (cellS0 c.Tn c.Td) c.R (-I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td)) = s := by
        intro s hs
        constructor
        · rw [mem_closedBall, dist_eq_norm] at hs ⊢
          have e : -I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td) - (it.1 : ℂ) / (c.Q : ℂ) =
              -I * (c.R : ℂ) * (s - rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q))) := by
            have hQc : (c.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
            unfold rho cellS0
            push_cast
            field_simp
            ring_nf
            rw [Complex.I_sq]
            ring
          rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
          have : (c.R : ℝ) * ((it.2.1 : ℝ) / (c.R * c.Q)) = (it.2.1 : ℝ) / c.Q := by
            field_simp
          rw [← this]
          exact mul_le_mul_of_nonneg_left hs hRr.le
        · unfold sv
          field_simp
          ring_nf
          rw [Complex.I_sq]
          ring
      obtain ⟨m1, e1⟩ := key s1 hs1
      obtain ⟨m2, e2⟩ := key s2 hs2
      have hv := hinj m1 m2 (by
        simp only [cellF]
        rw [e1, e2, heq])
      have := congrArg (sv (cellS0 c.Tn c.Td) c.R) hv
      rwa [e1, e2] at this

end MertensDisproof
