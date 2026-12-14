import BoundedInfluence.BoundedInfluenceRows

/-!
# Section dynamics, the 19-agent trajectory, and the rational cycles of least period 33 and 34

Starting on the section line at `x₀` with `Entry T x₀`, the physical dynamics runs through blocks
of 33 or 34 steps (`block`). `sec` lists the section points and `bstart` the block starts. Every
time `n` lies in exactly one block, the 19-agent trajectory is `cfg` of the physical state at all
times, and agent 13 (in V) is above `412/1000` exactly at offsets 1, 2, 3 of each block and below
`399/1000` otherwise.
-/

namespace BoundedInfluence

open Finset Aff

variable {T x₀ : ℝ}

/-- Section points. -/
noncomputable def sec (T x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => nextx T (sec T x₀ k)

/-- Block starts. -/
noncomputable def bstart (T x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bstart T x₀ k + blen T (sec T x₀ k)

theorem sec_entry (e : Entry T x₀) : ∀ k, Entry T (sec T x₀ k)
  | 0 => e
  | k + 1 => (block (sec_entry e k)).2.1

theorem blen_bounds (T x : ℝ) : 33 ≤ blen T x ∧ blen T x ≤ 34 := by
  unfold blen; split_ifs <;> omega

theorem iter_bstart (e : Entry T x₀) (k : ℕ) :
    (phys T)^[bstart T x₀ k] (x₀, H x₀) = (sec T x₀ k, H (sec T x₀ k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bstart, add_comm, Function.iterate_add_apply, ih]
    exact (block (sec_entry e k)).1

theorem decompose (n : ℕ) : ∃ k o, o < blen T (sec T x₀ k) ∧ n = bstart T x₀ k + o := by
  induction n with
  | zero => exact ⟨0, 0, by have := blen_bounds T (sec T x₀ 0); omega, rfl⟩
  | succ n ih =>
    obtain ⟨k, o, ho, rfl⟩ := ih
    by_cases h : o + 1 < blen T (sec T x₀ k)
    · exact ⟨k, o + 1, h, by omega⟩
    · refine ⟨k + 1, 0, by have := blen_bounds T (sec T x₀ (k + 1)); omega, ?_⟩
      rw [bstart]; omega

theorem state_facts (e : Entry T x₀) (k o : ℕ) (ho : o < blen T (sec T x₀ k)) :
    let p := (phys T)^[bstart T x₀ k + o] (x₀, H x₀)
    Box p.1 p.2 ∧ (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < p.2) ∧ (¬ (1 ≤ o ∧ o ≤ 3) → p.2 < 399 / 1000) := by
  intro p
  have hp : p = (phys T)^[o] (sec T x₀ k, H (sec T x₀ k)) := by
    simp only [p]; rw [add_comm, Function.iterate_add_apply, iter_bstart e]
  rw [hp]
  exact (block (sec_entry e k)).2.2 o ho

theorem box_all (e : Entry T x₀) (n : ℕ) :
    Box ((phys T)^[n] (x₀, H x₀)).1 ((phys T)^[n] (x₀, H x₀)).2 := by
  obtain ⟨k, o, ho, rfl⟩ := decompose (T := T) (x₀ := x₀) n
  exact (state_facts e k o ho).1

theorem traj_eq (e : Entry T x₀) (n : ℕ) :
    traj (r19 T) (cfg x₀ (H x₀)) n =
      cfg ((phys T)^[n] (x₀, H x₀)).1 ((phys T)^[n] (x₀, H x₀)).2 := by
  have hT := H_T_bounds e.hT1 e.hT2
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold traj at ih ⊢
    rw [Function.iterate_succ_apply', ih, step_cfg (box_all e n) hT.1 hT.2.le,
      Function.iterate_succ_apply']

theorem cfg_13 (X Y : ℝ) : cfg X Y 13 = Y := by
  simp [cfg, grp, gpos]

theorem card_image_cfg {X Y : ℝ} (hb : Box X Y) : (univ.image (cfg X Y)).card = 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have him : univ.image (cfg X Y) = {0, X, Y, 1} := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      unfold cfg grp
      split_ifs <;> simp [gpos]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp [cfg, grp, gpos]⟩
      · exact ⟨1, by simp [cfg, grp, gpos]⟩
      · exact ⟨13, by simp [cfg, grp, gpos]⟩
      · exact ⟨16, by simp [cfg, grp, gpos]⟩
  rw [him]
  have a1 : (0 : ℝ) ≠ X := by intro h; linarith
  have a2 : (0 : ℝ) ≠ Y := by intro h; linarith
  have a3 : (0 : ℝ) ≠ 1 := by norm_num
  have a4 : X ≠ Y := by intro h; linarith
  have a5 : X ≠ 1 := by intro h; linarith
  have a6 : Y ≠ 1 := by intro h; linarith
  rw [card_insert_of_notMem (by simp [a1, a2, a3]), card_insert_of_notMem (by simp [a4, a5]),
    card_insert_of_notMem (by simp [a6]), card_singleton]

/-! ## Rational data -/

/-- Rational group radii and the rational radii of the 19 agents. -/
def gradq (Tq : ℚ) : Fin 5 → ℚ := ![29/100, 22/125, 1347/10000, 71/100, 1 - Hq Tq]
def rq19 (Tq : ℚ) : Fin 19 → ℚ := fun j => gradq Tq (grp j)
def cfgq (X Y : ℚ) : Fin 19 → ℚ := fun j => ![0, X, Y, 1, 1] (grp j)

theorem rq19_cast (Tq : ℚ) : (fun j => (rq19 Tq j : ℝ)) = r19 Tq := by
  funext j
  unfold rq19 r19
  generalize grp j = a
  fin_cases a <;> simp [gradq, grad, Hq_cast]

theorem cfgq_cast (X : ℚ) : (fun j => (cfgq X (Hq X) j : ℝ)) = cfg X (H X) := by
  funext j
  unfold cfgq cfg
  generalize grp j = a
  fin_cases a <;> simp [gpos, Hq_cast]

/-- A one-block cycle gives an exact cycle of least period `blen`. -/
theorem cycle_of_fixed {xs : ℝ} (e : Entry T xs) (hfix : nextx T xs = xs) :
    Function.minimalPeriod (sbiStep (r19 T)) (cfg xs (H xs)) = blen T xs ∧
    ∀ t, (univ.image (traj (r19 T) (cfg xs (H xs)) t)).card = 4 := by
  set P := blen T xs with hP
  have hb := blen_bounds T xs
  have hblock := block e
  have hper : Function.IsPeriodicPt (sbiStep (r19 T)) P (cfg xs (H xs)) := by
    show (sbiStep (r19 T))^[P] (cfg xs (H xs)) = cfg xs (H xs)
    have := traj_eq e P
    unfold traj at this
    rw [this, hblock.1, hfix]
  have low_high : ∀ o < P, (1 ≤ o ∧ o ≤ 3 → 412 / 1000 < traj (r19 T) (cfg xs (H xs)) o 13) ∧
      (¬ (1 ≤ o ∧ o ≤ 3) → traj (r19 T) (cfg xs (H xs)) o 13 < 399 / 1000) := by
    intro o ho
    rw [traj_eq e, cfg_13]
    obtain ⟨-, a, b⟩ := hblock.2.2 o ho
    exact ⟨a, b⟩
  refine ⟨?_, fun t => by rw [traj_eq e]; exact card_image_cfg (box_all e t)⟩
  have hpos := hper.minimalPeriod_pos (by omega)
  have hdvd := hper.minimalPeriod_dvd
  by_contra hne
  set q := Function.minimalPeriod (sbiStep (r19 T)) (cfg xs (H xs))
  have hq2 : 2 * q ≤ P := by
    obtain ⟨c, hc⟩ := hdvd
    rcases c with _ | _ | c
    · omega
    · simp at hc; omega
    · rw [hc]; nlinarith
  have hqper : (sbiStep (r19 T))^[q] (cfg xs (H xs)) = cfg xs (H xs) :=
    Function.isPeriodicPt_minimalPeriod _ _
  have e3 : traj (r19 T) (cfg xs (H xs)) (3 + q) = traj (r19 T) (cfg xs (H xs)) 3 := by
    unfold traj; rw [Function.iterate_add_apply, hqper]
  have h3 := (low_high 3 (by omega)).1 ⟨by omega, le_rfl⟩
  have h3q := (low_high (3 + q) (by omega)).2 (by omega)
  rw [e3] at h3q
  linarith

theorem fix33 : let a := (rowsA 33).1
    let xs : ℚ := a.b / (1 - a.a)
    qA ≤ xs ∧ xs ≤ qB ∧ 2837 / 10000 ≤ xs ∧ a.ev xs = xs := by
  decide +kernel

theorem fix34 : let a := (rowsA 34).1
    let xs : ℚ := a.b / (1 - a.a)
    qA ≤ xs ∧ xs ≤ qB ∧ 2839 / 10000 ≤ xs ∧ a.ev xs = xs := by
  decide +kernel

theorem rational_cycle_of {Tq xs : ℚ} (e : Entry Tq xs) (hfix : nextx Tq xs = xs) :
    RationalCycleStatement (blen Tq xs) := by
  refine ⟨rq19 Tq, cfgq xs (Hq xs), ?_, ?_⟩
  · intro j
    have := r19_pos (H_T_bounds e.hT1 e.hT2).2 j
    rw [← rq19_cast] at this
    exact_mod_cast (show (0 : ℝ) < (rq19 Tq j : ℝ) from this)
  · rw [rq19_cast, cfgq_cast]
    exact cycle_of_fixed e hfix

/-- **An exact cycle of least period 33** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_33 : RationalCycleStatement 33 := by
  obtain ⟨h1, h2, h3, h4⟩ := fix33
  set xs : ℚ := (rowsA 33).1.b / (1 - (rowsA 33).1.a)
  have e : Entry ((2837 / 10000 : ℚ) : ℝ) (xs : ℝ) :=
    ⟨by norm_num, by norm_num, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hF : Fr xs = xs := by
    rw [Fr, ← ev_cast]; exact_mod_cast h4
  have hs : ((2837 / 10000 : ℚ) : ℝ) ≤ Fr xs := by rw [hF]; exact e.hxT
  have hl : blen ((2837 / 10000 : ℚ) : ℝ) xs = 33 := by rw [blen, ite_eq_left hs]
  have hn : nextx ((2837 / 10000 : ℚ) : ℝ) xs = xs := by rw [nextx, ite_eq_left hs, hF]
  have := rational_cycle_of e hn
  rwa [hl] at this

/-- **An exact cycle of least period 34** on 19 agents with rational data and four opinions. -/
theorem rational_cycle_34 : RationalCycleStatement 34 := by
  obtain ⟨h1, h2, h3, h4⟩ := fix34
  set xs : ℚ := (rowsA 34).1.b / (1 - (rowsA 34).1.a)
  have e : Entry ((2839 / 10000 : ℚ) : ℝ) (xs : ℝ) :=
    ⟨by norm_num, by norm_num, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hG : Gr xs = xs := by
    rw [Gr, ← ev_cast]; exact_mod_cast h4
  have hs : ¬ ((2839 / 10000 : ℚ) : ℝ) ≤ Fr xs := by
    have := (Fr_bounds e.hA e.hB).2.2
    push_cast; linarith
  have hl : blen ((2839 / 10000 : ℚ) : ℝ) xs = 34 := by rw [blen, ite_eq_right hs]
  have hn : nextx ((2839 / 10000 : ℚ) : ℝ) xs = xs := by rw [nextx, ite_eq_right hs, hG]
  have := rational_cycle_of e hn
  rwa [hl] at this

end BoundedInfluence
