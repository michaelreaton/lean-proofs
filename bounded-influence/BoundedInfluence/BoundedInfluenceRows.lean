import BoundedInfluence.BoundedInfluenceGroup

/-!
# The return lemma: one block of 33 or 34 steps over the whole interval `I`

Every state along a block is affine in the starting abscissa `x ∈ I = [A, B]`,
`A = 28377/100000`, `B = 28507/100000`. The rows are computed with rational affine coefficients
(`rowsA`), every guard is an affine inequality checked at the two endpoints by the kernel
(`check_rows`), and `block` turns this into a statement about the physical dynamics for every
threshold `T ∈ [2837/10000, 2839/10000]` and every `x ∈ I` with `T ≤ x`.
-/

namespace BoundedInfluence

/-- An affine map `t ↦ a t + b` with rational coefficients. -/
structure Aff where
  a : ℚ
  b : ℚ
deriving DecidableEq

namespace Aff

/-- Rational evaluation. -/
def ev (f : Aff) (t : ℚ) : ℚ := f.a * t + f.b

/-- Real evaluation. -/
noncomputable def eval (f : Aff) (t : ℝ) : ℝ := (f.a : ℝ) * t + f.b

/-- `c X + d Y + e`. -/
def lc (c d e : ℚ) (X Y : Aff) : Aff := ⟨c * X.a + d * Y.a, c * X.b + d * Y.b + e⟩

@[simp] theorem eval_lc (c d e : ℚ) (X Y : Aff) (t : ℝ) :
    (lc c d e X Y).eval t = c * X.eval t + d * Y.eval t + e := by
  simp only [lc, eval]; push_cast; ring

theorem ev_cast (f : Aff) (t : ℚ) : ((f.ev t : ℚ) : ℝ) = f.eval t := by
  simp [ev, eval]

/-- Positive at both endpoints of `[qA, qB]` (checked in `ℚ`). -/
def posAt (lo hi : ℚ) (f : Aff) : Bool := decide (0 < f.ev lo) && decide (0 < f.ev hi)

theorem pos_of_posAt {lo hi : ℚ} {f : Aff} (h : posAt lo hi f = true) {t : ℝ}
    (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) : 0 < f.eval t := by
  simp only [posAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hh⟩ := h
  have hl' : (0 : ℝ) < f.eval lo := by rw [← ev_cast]; exact_mod_cast hl
  have hh' : (0 : ℝ) < f.eval hi := by rw [← ev_cast]; exact_mod_cast hh
  simp only [eval] at hl' hh' ⊢
  rcases le_total 0 (f.a : ℝ) with ha | ha
  · nlinarith
  · nlinarith

end Aff

open Aff

/-- Endpoints of `I`. -/
def qA : ℚ := 28377 / 100000
def qB : ℚ := 28507 / 100000

/-- The identity and the section line `H`. -/
def idA : Aff := ⟨1, 0⟩
def HA : Aff := ⟨16 / 17, 2 / 17⟩

/-- One affine step with switch bits `u` (V hears D) and `v` (C does not hear V). -/
def stepA (u v : Bool) (p : Aff × Aff) : Aff × Aff :=
  ((if v then lc (12 / 13) 0 0 p.1 p.2 else lc (12 / 16) (3 / 16) 0 p.1 p.2),
   (if u then lc (12 / 18) (3 / 18) (3 / 18) p.1 p.2 else lc (12 / 17) (3 / 17) (2 / 17) p.1 p.2))

/-- The word `2 3 3 3 3 1 1 0 0 …`: bit `u` at row `o`. -/
def ubit (o : ℕ) : Bool := decide (o ≤ 4)
/-- Bit `v` at row `o`. -/
def vbit (o : ℕ) : Bool := decide (1 ≤ o ∧ o ≤ 6)

/-- The affine rows of the long block, started on the section line. -/
def rowsA : ℕ → Aff × Aff
  | 0 => (idA, HA)
  | o + 1 => stepA (ubit o) (vbit o) (rowsA o)

/-- `H` on rationals. -/
def Hq (z : ℚ) : ℚ := (16 * z + 2) / 17

/-- The guards of row `o`, each an affine function that must be positive on `I`. -/
def rowOK (o : ℕ) (p : Aff × Aff) : Bool :=
  let X := p.1; let Y := p.2
  posAt qA qB (lc 1 0 (-176 / 1000) X Y) &&
  posAt qA qB (lc (-1) 0 (29 / 100) X Y) &&
  posAt qA qB (lc 0 1 (-29 / 100) X Y) &&
  posAt qA qB (lc 0 (-1) (1 - 1347 / 10000) X Y) &&
  posAt qA qB (lc 1 (-1) (176 / 1000) X Y) &&
  posAt qA qB (if vbit o then lc (-1) 1 (-1347 / 10000) X Y else lc 1 (-1) (1347 / 10000) X Y) &&
  posAt qA qB (if 1 ≤ o ∧ o ≤ 4 then lc 0 1 (-Hq (2839 / 10000)) X Y
    else if 5 ≤ o ∧ o ≤ 32 then lc 0 (-1) (Hq (2837 / 10000)) X Y else lc 0 0 1 X Y) &&
  posAt qA qB (if 1 ≤ o ∧ o ≤ 3 then lc 0 1 (-412 / 1000) X Y else lc 0 (-1) (399 / 1000) X Y)

/-- The whole numerical certificate. -/
def certificate : Bool :=
  (List.range 34).all (fun o => rowOK o (rowsA o)) &&
  decide ((rowsA 33).2 = lc (16 / 17) 0 (2 / 17) (rowsA 33).1 (rowsA 33).1) &&
  decide ((rowsA 34).2 = lc (16 / 17) 0 (2 / 17) (rowsA 34).1 (rowsA 34).1) &&
  decide (qA < (rowsA 33).1.ev qA) &&
  decide (2837 / 10000 < (rowsA 33).1.ev qA) &&
  decide ((rowsA 33).1.ev qA < (rowsA 33).1.ev qB) &&
  decide ((rowsA 33).1.ev qB < 2839 / 10000) &&
  decide (2839 / 10000 < (rowsA 34).1.ev qA) &&
  decide ((rowsA 34).1.ev qA < (rowsA 34).1.ev qB) &&
  decide ((rowsA 34).1.ev qB < qB)

theorem certificate_ok : certificate = true := by decide +kernel

theorem cert_parts :
    (∀ o < 34, rowOK o (rowsA o) = true) ∧
    (rowsA 33).2 = lc (16 / 17) 0 (2 / 17) (rowsA 33).1 (rowsA 33).1 ∧
    (rowsA 34).2 = lc (16 / 17) 0 (2 / 17) (rowsA 34).1 (rowsA 34).1 ∧
    qA < (rowsA 33).1.ev qA ∧ 2837 / 10000 < (rowsA 33).1.ev qA ∧
    (rowsA 33).1.ev qA < (rowsA 33).1.ev qB ∧ (rowsA 33).1.ev qB < 2839 / 10000 ∧
    2839 / 10000 < (rowsA 34).1.ev qA ∧ (rowsA 34).1.ev qA < (rowsA 34).1.ev qB ∧
    (rowsA 34).1.ev qB < qB := by
  have h := certificate_ok
  simp only [certificate, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Real evaluation of a pair of affine rows. -/
noncomputable def pev (p : Aff × Aff) (x : ℝ) : ℝ × ℝ := (p.1.eval x, p.2.eval x)

/-- The short return map `F` (33 steps) and the long one `G` (34 steps). -/
noncomputable def Fr (x : ℝ) : ℝ := (rowsA 33).1.eval x
noncomputable def Gr (x : ℝ) : ℝ := (rowsA 34).1.eval x

theorem Hq_cast (z : ℚ) : ((Hq z : ℚ) : ℝ) = H z := by
  simp [Hq, H]

theorem row_facts {o : ℕ} (ho : o < 34) {x : ℝ} (hA : (qA : ℝ) ≤ x) (hB : x ≤ qB) :
    Box (pev (rowsA o) x).1 (pev (rowsA o) x).2 ∧
    (vbit o = true ↔ 1347 / 10000 < (pev (rowsA o) x).2 - (pev (rowsA o) x).1) ∧
    (1 ≤ o ∧ o ≤ 4 → H (2839 / 10000) < (pev (rowsA o) x).2) ∧
    (5 ≤ o ∧ o ≤ 32 → (pev (rowsA o) x).2 < H (2837 / 10000)) ∧
    (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < (pev (rowsA o) x).2) ∧
    (¬ (1 ≤ o ∧ o ≤ 3) → (pev (rowsA o) x).2 < 399 / 1000) := by
  have h := cert_parts.1 o ho
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have e1 := pos_of_posAt h1 hA hB
  have e2 := pos_of_posAt h2 hA hB
  have e3 := pos_of_posAt h3 hA hB
  have e4 := pos_of_posAt h4 hA hB
  have e5 := pos_of_posAt h5 hA hB
  simp only [eval_lc] at e1 e2 e3 e4 e5
  simp only [pev]
  set X := (rowsA o).1.eval x
  set Y := (rowsA o).2.eval x
  push_cast at e1 e2 e3 e4 e5
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hv : vbit o = true
    · rw [ite_eq_left hv] at h6
      have e6 := pos_of_posAt h6 hA hB
      simp only [eval_lc] at e6; push_cast at e6
      exact ⟨fun _ => by linarith, fun _ => hv⟩
    · rw [ite_eq_right hv] at h6
      have e6 := pos_of_posAt h6 hA hB
      simp only [eval_lc] at e6; push_cast at e6
      exact ⟨fun h => absurd h hv, fun h => by linarith⟩
  · intro hc
    rw [ite_eq_left hc] at h7
    have e7 := pos_of_posAt h7 hA hB
    simp only [eval_lc] at e7; push_cast [Hq_cast] at e7
    linarith
  · intro hc
    have hc' : ¬ (1 ≤ o ∧ o ≤ 4) := by omega
    rw [ite_eq_right hc', ite_eq_left hc] at h7
    have e7 := pos_of_posAt h7 hA hB
    simp only [eval_lc] at e7; push_cast [Hq_cast] at e7
    linarith
  · intro hc
    rw [ite_eq_left hc] at h8
    have e8 := pos_of_posAt h8 hA hB
    simp only [eval_lc] at e8; push_cast at e8
    linarith
  · intro hc
    rw [ite_eq_right hc] at h8
    have e8 := pos_of_posAt h8 hA hB
    simp only [eval_lc] at e8; push_cast at e8
    linarith

theorem phys_pev {T : ℝ} (p : Aff × Aff) (x : ℝ) (u v : Bool)
    (hu : H T ≤ (pev p x).2 ↔ u = true)
    (hv : 1347 / 10000 < (pev p x).2 - (pev p x).1 ↔ v = true) :
    phys T (pev p x) = pev (stepA u v p) x := by
  simp only [pev] at hu hv
  cases u <;> cases v <;> simp only [Bool.false_eq_true, iff_false, iff_true] at hu hv <;>
    simp only [phys, stepA, pev, hu, hv, ↓reduceIte, Bool.false_eq_true, eval_lc] <;>
    push_cast <;> ext <;> simp <;> ring

theorem eval_affine_bounds (f : Aff) {lo hi : ℚ} (h : f.ev lo < f.ev hi) {t : ℝ}
    (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    ((f.ev lo : ℚ) : ℝ) ≤ f.eval t ∧ f.eval t ≤ ((f.ev hi : ℚ) : ℝ) := by
  have h' : ((f.ev lo : ℚ) : ℝ) < f.ev hi := by exact_mod_cast h
  simp only [ev, eval] at h' ⊢
  push_cast at h' ⊢
  have hlh : (lo : ℝ) ≤ hi := le_trans h1 h2
  have ha : (0 : ℝ) < f.a := by
    by_contra hc; push Not at hc
    have : (f.a : ℝ) * (hi - lo) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have k1 : (f.a : ℝ) * lo ≤ f.a * t := mul_le_mul_of_nonneg_left h1 ha.le
  have k2 : (f.a : ℝ) * t ≤ f.a * hi := mul_le_mul_of_nonneg_left h2 ha.le
  constructor <;> linarith

theorem Fr_bounds {x : ℝ} (hA : (qA : ℝ) ≤ x) (hB : x ≤ qB) :
    (qA : ℝ) < Fr x ∧ (2837 / 10000 : ℝ) < Fr x ∧ Fr x < 2839 / 10000 := by
  obtain ⟨-, -, -, c1, c2, c3, c4, -, -, -⟩ := cert_parts
  obtain ⟨l, u⟩ := eval_affine_bounds (rowsA 33).1 c3 hA hB
  have c1' : (qA : ℝ) < ((rowsA 33).1.ev qA : ℚ) := by exact_mod_cast c1
  have c2' := (Rat.cast_lt (K := ℝ)).2 c2; push_cast at c2'
  have c4' := (Rat.cast_lt (K := ℝ)).2 c4; push_cast at c4'
  exact ⟨by unfold Fr; linarith, by unfold Fr; linarith, by unfold Fr; linarith⟩

theorem Gr_bounds {x : ℝ} (hA : (qA : ℝ) ≤ x) (hB : x ≤ qB) :
    (2839 / 10000 : ℝ) < Gr x ∧ Gr x < qB := by
  obtain ⟨-, -, -, -, -, -, -, c1, c2, c3⟩ := cert_parts
  obtain ⟨l, u⟩ := eval_affine_bounds (rowsA 34).1 c2 hA hB
  have c1' := (Rat.cast_lt (K := ℝ)).2 c1; push_cast at c1'
  have c3' := (Rat.cast_lt (K := ℝ)).2 c3
  exact ⟨by unfold Gr; linarith, by unfold Gr; linarith⟩

theorem pev_zero (x : ℝ) : pev (rowsA 0) x = (x, H x) := by
  simp [pev, rowsA, idA, HA, eval, H]; ring

theorem pev_33 (x : ℝ) : pev (rowsA 33) x = (Fr x, H (Fr x)) := by
  have h := cert_parts.2.1
  simp only [pev, Fr, H]
  rw [h, eval_lc]; push_cast; ext <;> simp; ring

theorem pev_34 (x : ℝ) : pev (rowsA 34) x = (Gr x, H (Gr x)) := by
  have h := cert_parts.2.2.1
  simp only [pev, Gr, H]
  rw [h, eval_lc]; push_cast; ext <;> simp; ring

theorem H_mono {a b : ℝ} (h : a ≤ b) : H a ≤ H b := by unfold H; linarith
theorem H_lt_iff {a b : ℝ} : H a ≤ H b ↔ a ≤ b := by unfold H; constructor <;> intro h <;> linarith

/-- Hypotheses of the return lemma. -/
structure Entry (T x : ℝ) : Prop where
  hT1 : 2837 / 10000 ≤ T
  hT2 : T ≤ 2839 / 10000
  hA : (qA : ℝ) ≤ x
  hB : x ≤ qB
  hxT : T ≤ x

theorem H_T_bounds {T : ℝ} (h1 : 2837 / 10000 ≤ T) (h2 : T ≤ 2839 / 10000) :
    29 / 100 ≤ H T ∧ H T < 1 := by
  unfold H; constructor <;> linarith

/-- One physical step along the rows, as long as the switch bits agree. -/
theorem rows_step {T x : ℝ} (e : Entry T x) {o : ℕ} (ho : o < 34)
    (hu : o = 33 → ¬ T ≤ Fr x) :
    phys T (pev (rowsA o) x) = pev (rowsA (o + 1)) x := by
  obtain ⟨hb, hv, h14, h532, -, -⟩ := row_facts ho e.hA e.hB
  rw [rowsA]
  apply phys_pev
  · -- the u switch
    unfold ubit
    by_cases h0 : o = 0
    · subst h0
      rw [pev_zero]; simp only [decide_eq_true_eq]
      exact ⟨fun _ => by omega, fun _ => H_mono e.hxT⟩
    by_cases h4 : o ≤ 4
    · have := h14 ⟨by omega, h4⟩
      have := H_mono e.hT2
      simp only [decide_eq_true_eq]
      exact ⟨fun _ => h4, fun _ => by linarith⟩
    by_cases h32 : o ≤ 32
    · have := h532 ⟨by omega, h32⟩
      have := H_mono e.hT1
      simp only [decide_eq_true_eq]
      exact ⟨fun h => by linarith, fun h => absurd h h4⟩
    · have h33 : o = 33 := by omega
      subst h33
      rw [pev_33]
      simp only [decide_eq_true_eq, H_lt_iff]
      exact ⟨fun h => absurd h (hu rfl), fun h => by omega⟩
  · exact hv.symm

theorem rows_iter {T x : ℝ} (e : Entry T x) {o : ℕ} (ho : o ≤ 33) :
    (phys T)^[o] (x, H x) = pev (rowsA o) x := by
  induction o with
  | zero => simp [pev_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact rows_step e (by omega) (fun h => by omega)

/-- Length of the block started at `x`. -/
noncomputable def blen (T x : ℝ) : ℕ := if T ≤ Fr x then 33 else 34

/-- Section point after the block started at `x`. -/
noncomputable def nextx (T x : ℝ) : ℝ := if T ≤ Fr x then Fr x else Gr x

/-- **The return lemma.** -/
theorem block {T x : ℝ} (e : Entry T x) :
    (phys T)^[blen T x] (x, H x) = (nextx T x, H (nextx T x)) ∧
    Entry T (nextx T x) ∧
    ∀ o < blen T x, Box ((phys T)^[o] (x, H x)).1 ((phys T)^[o] (x, H x)).2 ∧
      (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < ((phys T)^[o] (x, H x)).2) ∧
      (¬ (1 ≤ o ∧ o ≤ 3) → ((phys T)^[o] (x, H x)).2 < 399 / 1000) := by
  have hF := Fr_bounds e.hA e.hB
  have hG := Gr_bounds e.hA e.hB
  have hAB : (qA : ℝ) < qB := by norm_num [qA, qB]
  have hT2 := e.hT2
  have pre : ∀ o < 34, o ≤ 33 → (o = 33 → ¬ T ≤ Fr x) →
      Box ((phys T)^[o] (x, H x)).1 ((phys T)^[o] (x, H x)).2 ∧
      (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < ((phys T)^[o] (x, H x)).2) ∧
      (¬ (1 ≤ o ∧ o ≤ 3) → ((phys T)^[o] (x, H x)).2 < 399 / 1000) := by
    intro o ho ho' _
    rw [rows_iter e ho']
    obtain ⟨hb, -, -, -, hh, hl⟩ := row_facts ho e.hA e.hB
    exact ⟨hb, hh, hl⟩
  unfold blen nextx
  split_ifs with hs
  · refine ⟨?_, ⟨e.hT1, e.hT2, by linarith, by linarith, hs⟩, ?_⟩
    · rw [rows_iter e le_rfl, pev_33]
    · intro o ho
      exact pre o (by omega) (by omega) (fun h => by omega)
  · refine ⟨?_, ⟨e.hT1, e.hT2, by linarith, by linarith, by linarith⟩, ?_⟩
    · rw [show 34 = 33 + 1 from rfl, Function.iterate_succ_apply', rows_iter e le_rfl,
        rows_step e (by omega) (fun _ => hs), pev_34]
    · intro o ho
      exact pre o ho (by omega) (fun _ => hs)

end BoundedInfluence
