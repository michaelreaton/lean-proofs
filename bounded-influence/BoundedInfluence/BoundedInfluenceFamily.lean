import BoundedInfluence.BoundedInfluenceRotation

/-!
# Unbounded least periods: exact rational cycles of least period `34 n − 1`

For `n ≥ 1` the word of `n` blocks, `n − 1` long ones followed by one short one, closes up:
`x* = F (G^(n−1) x*)` is rational, and with `T = x*` the physical system executes exactly that
word (the section points `G^j x*` increase in `j`, so only the last block is short). The cycle
has length `34 (n − 1) + 33 = 34 n − 1`, and no shorter time returns to the initial state: no
state inside a block other than its start lies on the horizontal level `y = H x*` (at offset 33
of a long block the state does lie on the sloping section line `y = H x`, but at an abscissa
below `T`), and every subsequent block start before the return lies above `x*`.
-/

namespace BoundedInfluence

open Finset Aff

/-- No state strictly inside a block lies on the horizontal `y = H z` for `T ≤ z < 2839/10000`. -/
theorem row_ne_line {T x : ℝ} (e : Entry T x) {o : ℕ} (ho0 : 0 < o) (ho : o < blen T x)
    {z : ℝ} (hz1 : T ≤ z) (hz2 : z < 2839 / 10000) :
    ((phys T)^[o] (x, H x)).2 ≠ H z := by
  have hb := blen_bounds T x
  rw [rows_iter e (by omega)]
  obtain ⟨-, -, h14, h532, h13, -⟩ := row_facts (by omega : o < 34) e.hA e.hB
  have hTz := H_mono hz1
  have hT1 := H_mono e.hT1
  have hHz : H z < H (2839 / 10000) := by unfold H; linarith
  have hHz' : H (2839 / 10000) < 412 / 1000 := by unfold H; norm_num
  intro hy
  by_cases a : o ≤ 3
  · have := h13 ⟨by omega, a⟩; linarith
  by_cases b : o ≤ 4
  · have := h14 ⟨by omega, b⟩; linarith
  by_cases c : o ≤ 32
  · have := h532 ⟨by omega, c⟩; linarith
  · have h33 : o = 33 := by omega
    subst h33
    have hl : ¬ T ≤ Fr x := by
      intro h; unfold blen at ho; rw [ite_eq_left h] at ho; omega
    rw [pev_33] at hy
    have : Fr x < z := by push Not at hl; linarith
    simp only at hy
    unfold H at hy
    linarith

/-! ## Rational composites -/

/-- Composition `f ∘ g` of affine maps. -/
def Aff.comp (f g : Aff) : Aff := ⟨f.a * g.a, f.a * g.b + f.b⟩

theorem Aff.eval_comp (f g : Aff) (t : ℝ) : (f.comp g).eval t = f.eval (g.eval t) := by
  simp only [Aff.comp, Aff.eval]; push_cast; ring

/-- `G^j` as an affine map. -/
def Gpow : ℕ → Aff
  | 0 => idA
  | j + 1 => (rowsA 34).1.comp (Gpow j)

theorem Gpow_eval (j : ℕ) (t : ℝ) : (Gpow j).eval t = Gr^[j] t := by
  induction j generalizing t with
  | zero => simp [Gpow, idA, Aff.eval]
  | succ j ih => rw [Gpow, Aff.eval_comp, ih, Function.iterate_succ_apply']; rfl

theorem Gpow_a (j : ℕ) : (Gpow j).a = (rowsA 34).1.a ^ j := by
  induction j with
  | zero => simp [Gpow, idA]
  | succ j ih => simp [Gpow, Aff.comp, ih, pow_succ, mul_comm]

/-- The cycle map `F ∘ G^(n−1)`. -/
def cyc (n : ℕ) : Aff := (rowsA 33).1.comp (Gpow (n - 1))

theorem slopes : (0 : ℚ) < (rowsA 33).1.a ∧ (rowsA 33).1.a < 1 ∧
    (0 : ℚ) < (rowsA 34).1.a ∧ (rowsA 34).1.a < 1 := by
  obtain ⟨-, -, -, -, c2, c3, c4, c5, c6, c7⟩ := cert_parts
  simp only [ev, qA, qB] at c2 c3 c4 c5 c6 c7
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem cyc_a (n : ℕ) : 0 < (cyc n).a ∧ (cyc n).a < 1 := by
  obtain ⟨f0, f1, g0, g1⟩ := slopes
  have hp0 : 0 < (rowsA 34).1.a ^ (n - 1) := pow_pos g0 _
  have hp1 : (rowsA 34).1.a ^ (n - 1) ≤ 1 := pow_le_one₀ g0.le g1.le
  simp only [cyc, Aff.comp, Gpow_a]
  constructor
  · positivity
  · nlinarith

/-- The fixed point of the cycle map. -/
def xcyc (n : ℕ) : ℚ := (cyc n).b / (1 - (cyc n).a)

theorem xcyc_fixed (n : ℕ) : (cyc n).eval (xcyc n) = xcyc n := by
  have h := (cyc_a n).2
  have hne : (1 : ℝ) - (cyc n).a ≠ 0 := by
    have : ((cyc n).a : ℝ) < 1 := by exact_mod_cast h
    linarith
  simp only [Aff.eval, xcyc]; push_cast
  field_simp
  ring

theorem cyc_eval (n : ℕ) (t : ℝ) : (cyc n).eval t = Fr (Gr^[n - 1] t) := by
  rw [cyc, Aff.eval_comp, Gpow_eval]; rfl

theorem Gr_iter_mem {t : ℝ} (h1 : (qA : ℝ) ≤ t) (h2 : t ≤ qB) (j : ℕ) :
    (qA : ℝ) ≤ Gr^[j] t ∧ Gr^[j] t ≤ qB := by
  induction j with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hG := Gr_bounds ih.1 ih.2
    have : (qA : ℝ) < 2839 / 10000 := by norm_num [qA]
    exact ⟨by linarith [hG.1], hG.2.le⟩

theorem xcyc_mem (n : ℕ) : (qA : ℝ) ≤ xcyc n ∧ (xcyc n : ℝ) ≤ qB ∧
    (2837 / 10000 : ℝ) < xcyc n ∧ (xcyc n : ℝ) < 2839 / 10000 := by
  -- the cycle map sends `I` into `F(I) ⊂ (2837/10000, 2839/10000)`, so its fixed point lies there
  have hA : (qA : ℝ) ≤ qA := le_rfl
  have hAB : (qA : ℝ) ≤ qB := by norm_num [qA, qB]
  have mA := Gr_iter_mem hA hAB (n - 1)
  have mB := Gr_iter_mem hAB le_rfl (n - 1)
  have cA := Fr_bounds mA.1 mA.2
  have cB := Fr_bounds mB.1 mB.2
  have ha := cyc_a n
  have ha0 : (0 : ℝ) < (cyc n).a := by exact_mod_cast ha.1
  have ha1 : ((cyc n).a : ℝ) < 1 := by exact_mod_cast ha.2
  have fx := xcyc_fixed n
  rw [← cyc_eval] at cA cB
  simp only [Aff.eval] at cA cB fx
  set a : ℝ := ((cyc n).a : ℝ)
  set b : ℝ := ((cyc n).b : ℝ)
  set X : ℝ := ((xcyc n : ℚ) : ℝ)
  have h1a : 0 < 1 - a := by linarith
  have hqB : (2839 / 10000 : ℝ) < qB := by norm_num [qB]
  have hXa : (qA : ℝ) < X := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h h1a.le
    nlinarith [cA.1]
  have hXb : X < qB := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h h1a.le
    nlinarith [cB.2.2]
  have l1 : a * qA ≤ a * X := mul_le_mul_of_nonneg_left hXa.le ha0.le
  have l2 : a * X ≤ a * qB := mul_le_mul_of_nonneg_left hXb.le ha0.le
  refine ⟨hXa.le, hXb.le, by linarith [cA.2.1], by linarith [cB.2.2]⟩

/-! ## The cycle -/

theorem Gr_iter_strictMono {t : ℝ} (h : t < Gr t) : StrictMono (fun j => Gr^[j] t) := by
  refine strictMono_nat_of_lt_succ (fun j => ?_)
  show Gr^[j] t < Gr^[j + 1] t
  rw [Function.iterate_succ_apply]
  exact (Gr_strictMono.iterate j) h

/-- **Least periods `34 n − 1` for every `n ≥ 1`.** -/
theorem rational_cycle_family (n : ℕ) (hn : 1 ≤ n) : RationalCycleStatement (34 * n - 1) := by
  set X : ℚ := xcyc n with hX
  obtain ⟨m1, m2, m3, m4⟩ := xcyc_mem n
  set T : ℝ := (X : ℝ)
  have e0 : Entry T X := ⟨m3.le, m4.le, m1, m2, le_rfl⟩
  have hXG : (X : ℝ) < Gr X := by have := (Gr_bounds m1 m2).1; linarith
  have smono := Gr_iter_strictMono hXG
  -- section points before the last block
  have memj : ∀ j, (qA : ℝ) ≤ Gr^[j] X ∧ Gr^[j] X ≤ qB := Gr_iter_mem m1 m2
  have entj : ∀ j, Entry T (Gr^[j] X) := by
    intro j
    refine ⟨m3.le, m4.le, (memj j).1, (memj j).2, ?_⟩
    rcases j with _ | j
    · exact le_rfl
    · rw [Function.iterate_succ_apply']
      have := (Gr_bounds (memj j).1 (memj j).2).1; linarith
  have hlast : Fr (Gr^[n - 1] X) = X := by rw [← cyc_eval]; exact_mod_cast xcyc_fixed n
  have long : ∀ j, j < n - 1 → ¬ T ≤ Fr (Gr^[j] X) := by
    intro j hj h
    have := Fr_strictMono (smono hj)
    rw [hlast] at this; linarith
  have short : T ≤ Fr (Gr^[n - 1] X) := by rw [hlast]
  have hsec : ∀ k, k ≤ n - 1 → sec T X k = Gr^[k] X := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sec, ih (by omega), nextx, ite_eq_right (long k (by omega)), Function.iterate_succ_apply']
  have hbs : ∀ k, k ≤ n - 1 → bstart T X k = 34 * k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [bstart, ih (by omega), hsec k (by omega), blen, ite_eq_right (long k (by omega))]; ring
  have hsecn : sec T X n = X := by
    rw [show n = (n - 1) + 1 by omega, sec, hsec _ le_rfl, nextx, ite_eq_left short, hlast]
  have hbsn : bstart T X n = 34 * n - 1 := by
    rw [show n = (n - 1) + 1 by omega, bstart, hbs _ le_rfl, hsec _ le_rfl, blen, ite_eq_left short]
    omega
  set P := 34 * n - 1
  have hT := H_T_bounds e0.hT1 e0.hT2
  -- the 19-agent statement
  refine ⟨rq19 X, cfgq X (Hq X), ?_, ?_⟩
  · intro j
    have := r19_pos hT.2 j
    rw [← rq19_cast] at this
    exact_mod_cast (show (0 : ℝ) < (rq19 X j : ℝ) from this)
  rw [rq19_cast, cfgq_cast]
  refine ⟨?_, fun t => by rw [traj_eq e0]; exact card_image_cfg (box_all e0 t)⟩
  have hper : Function.IsPeriodicPt (sbiStep (r19 T)) P (cfg X (H X)) := by
    show (sbiStep (r19 T))^[P] (cfg X (H X)) = cfg X (H X)
    have := traj_eq e0 P
    unfold traj at this
    rw [this, ← hbsn, iter_bstart e0, hsecn]
  have hpos := hper.minimalPeriod_pos (by omega)
  have hdvd := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
  by_contra hne
  set q := Function.minimalPeriod (sbiStep (r19 T)) (cfg X (H X))
  have hq : q < P := lt_of_le_of_ne hdvd hne
  have hqper : traj (r19 T) (cfg X (H X)) q = cfg X (H X) :=
    Function.isPeriodicPt_minimalPeriod _ _
  rw [traj_eq e0] at hqper
  have hx := congrFun hqper 1
  have hy := congrFun hqper 13
  simp only [cfg_13] at hy
  have hx' : ((phys T)^[q] (X, H X)).1 = X := by simpa [cfg, grp, gpos] using hx
  obtain ⟨k, o, ho, hko⟩ := decompose (T := T) (x₀ := X) q
  have hk : k < n := by
    by_contra hk; push Not at hk
    have := (strictMono_nat_of_lt_succ (fun k => by
      show bstart T X k < bstart T X (k + 1)
      rw [bstart]; have := blen_bounds T (sec T X k); omega)).monotone hk
    omega
  have hst : (phys T)^[q] (X, H X) = (phys T)^[o] (sec T X k, H (sec T X k)) := by
    rw [hko, add_comm, Function.iterate_add_apply, iter_bstart e0]
  rcases Nat.eq_zero_or_pos o with ho0 | ho0
  · -- a later block start: its section point is a `G`-image, above `X`
    subst ho0
    rw [hst] at hx'
    simp only [Function.iterate_zero, id] at hx'
    have hk0 : k ≠ 0 := by
      rintro rfl; simp [bstart] at hko; omega
    rw [hsec k (by omega)] at hx'
    have := smono (Nat.pos_of_ne_zero hk0)
    simp only [Function.iterate_zero, id] at this
    linarith
  · rw [hst] at hy
    exact row_ne_line (sec_entry e0 k) ho0 ho le_rfl m4 hy

end BoundedInfluence
