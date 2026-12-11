module

public import OpinionGrid.Operators
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
# The discrete Deffuant–Weisbuch opinion chain converges from every start

Jan Lorenz, *Fixed points in models of continuous opinion dynamics under bounded confidence*
(arXiv:0806.1587v1, 2008), §3.3.1, studies a population spread over opinion classes `1, …, n`.
The state is a distribution `p` in the simplex; `ε` is a nonnegative integer bound of confidence.  In one
round the mass of class `k` changes by equation (7) of that paper:

    Δp_k =   ∑_{(i,j) : (i+j)/2 = k,       2 ≤ |i−j| ≤ ε}      p_i p_j
           + ∑_{(i,j) : (i+j)/2 = k ± 1/2, 2 ≤ |i−j| ≤ ε}  ½ · p_i p_j
           − p_k ∑_{j : 2 ≤ |j−k| ≤ ε} p_j ,

the first two sums over ordered pairs.  After proving that the chain has no periodic orbit other than
a fixed point the paper states:

> **Conjecture.** For every `p(0) ∈ △^{n−1} ⊂ ℝ^n` the interactive DW Markov chain `(p(t))`
> converges to a fixed point.

This file proves the conjecture for every `n`, every nonnegative integer `ε` and every initial
distribution.

* `Near ε i j`       the two classes interact: `2 ≤ |i − j| ≤ ε`;
* `delta ε p k`      equation (7), term by term;
* `step ε p`         one round, `p + Δp`;
* `energy p`         `∑ k² p_k`, the second moment;
* `step_mem_simplex`                 the simplex is preserved;
* `energy_sub_energy_step`           the energy identity;
* `sum_abs_step_sub_le`              `‖step p − p‖₁ ≤ 2 (E(p) − E(step p))` for `p ≥ 0`;
* `step_eq_self_iff`                 the fixed points (Theorem 3 of the paper);
* `deffuantWeisbuch_converges`       **the conjecture**;
* `sum_abs_limit_sub_iterate_le`     the distance from the state to the limit;
* `qso`, `qso_op_eq_step`, `qso_regular`   the chain as a quadratic stochastic operator of
                                           `OpinionGrid.Operators`, which is regular;
* `transitionMatrix`                 the matrix `B^DW` of §3.2 of the paper, entry by entry;
* `sum_mul_transitionMatrix`         `p B^DW(p) = p + Δp`: the matrix chain is equation (7);
* `deffuantWeisbuch_matrix_chain_converges`   the conjecture for the matrix chain (3)–(4).

Conventions.  Classes are indexed by `Fin n`, that is `0, …, n − 1`, where the paper writes
`1, …, n`.  Distances `|i − j|` and the conditions `(i + j)/2 = k`, `(i + j)/2 = k ± 1/2` do not
change when every label is shifted by one, so the two chains are the same.  The conditions on
half-integers are written without fractions: `(i + j)/2 = k` is `i + j = 2k`, and
`(i + j)/2 = k ± 1/2` is `i + j = 2k + 1` or `i + j + 1 = 2k`.  Convergence is in the product
topology of `Fin n → ℝ`, that is, coordinate by coordinate; on a finite-dimensional space this is
convergence in every norm.

The idea.  A meeting of two classes at distance at least two lowers `∑ k² p_k` by at least as much
mass as it moves.  So the total distance the distribution travels, over all time, is at most twice
the energy it starts with; a path of finite length has an end point.
-/

@[expose] public section

namespace OpinionGrid

open Finset Filter Topology

variable {n : ℕ}

/-! ## 1. The model -/

/-- Classes `i` and `j` interact: they are within the bound of confidence `ε` and are not equal
or adjacent, `2 ≤ |i − j| ≤ ε`. -/
def Near (ε : ℕ) (i j : Fin n) : Prop :=
  2 ≤ |(i : ℤ) - (j : ℤ)| ∧ |(i : ℤ) - (j : ℤ)| ≤ (ε : ℤ)

instance (ε : ℕ) (i j : Fin n) : Decidable (Near ε i j) := by
  unfold Near
  infer_instance

/-- Equation (7) of the paper: the change of the mass of class `k` in one round.  The first two
sums are the mass joining `k` (the midpoint of `i` and `j` is `k`, or is one of `k ± 1/2` and half
of the pair rounds to `k`); the last term is the mass leaving `k`. -/
noncomputable def delta (ε : ℕ) (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + j = 2 * k ∧ Near ε i j then p i * p j else 0)
    + (∑ i : Fin n, ∑ j : Fin n,
        if ((i : ℕ) + j = 2 * k + 1 ∨ (i : ℕ) + j + 1 = 2 * k) ∧ Near ε i j
        then 1 / 2 * (p i * p j) else 0)
    - p k * ∑ j : Fin n, if Near ε j k then p j else 0

/-- One round of the chain: `p(t + 1) = p(t) + Δp(t)`. -/
noncomputable def step (ε : ℕ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun k => p k + delta ε p k

/-- The second moment `∑ k² p_k` of a distribution. -/
noncomputable def energy (p : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 * p k

/-! ## 2. Meetings: the same chain, pair by pair -/

/-- `Near` without absolute values. -/
theorem near_iff {ε : ℕ} {i j : Fin n} :
    Near ε i j ↔
      ((i : ℕ) + 2 ≤ j ∧ (j : ℕ) ≤ i + ε) ∨ ((j : ℕ) + 2 ≤ i ∧ (i : ℕ) ≤ j + ε) := by
  unfold Near
  rw [le_abs, abs_le]
  omega

theorem near_comm {ε : ℕ} {i j : Fin n} : Near ε i j ↔ Near ε j i := by
  rw [near_iff, near_iff]
  tauto

/-- The class at, or just below, the midpoint of `i` and `j`: `⌊(i + j)/2⌋`. -/
def lo (i j : Fin n) : Fin n :=
  ⟨((i : ℕ) + j) / 2, by have := i.isLt; have := j.isLt; omega⟩

/-- The class at, or just above, the midpoint of `i` and `j`: `⌈(i + j)/2⌉`. -/
def hi (i j : Fin n) : Fin n :=
  ⟨((i : ℕ) + j + 1) / 2, by have := i.isLt; have := j.isLt; omega⟩

theorem lo_comm (i j : Fin n) : lo i j = lo j i := by
  simp [lo, add_comm]

theorem hi_comm (i j : Fin n) : hi i j = hi j i := by
  simp [hi, add_comm]

/-- The rate at which class `i` meets class `j`: `p_i p_j` if they interact, zero otherwise. -/
noncomputable def meet (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if Near ε i j then p i * p j else 0

theorem meet_comm (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : meet ε p i j = meet ε p j i := by
  unfold meet
  by_cases h : Near ε i j
  · rw [ite_eq_left h, ite_eq_left (near_comm.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (near_comm.mp h'))]

theorem meet_nonneg (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) (i j : Fin n) :
    0 ≤ meet ε p i j := by
  unfold meet
  split_ifs
  · exact mul_nonneg (hp i) (hp j)
  · exact le_rfl

/-- A weighted transfer: every ordered pair `(i, j)` sends `a · w i j` to the lower midpoint,
`b · w i j` to the upper midpoint and `c · w i j` to `i` itself. -/
noncomputable def transfer (w : Fin n → Fin n → ℝ) (a b c : ℝ) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, w i j *
    (a * (if lo i j = k then 1 else 0) + b * (if hi i j = k then 1 else 0)
      + c * (if i = k then 1 else 0))

/-- Summing a transfer against a weight `f` on the classes. -/
theorem sum_mul_transfer (w : Fin n → Fin n → ℝ) (a b c : ℝ) (f : Fin n → ℝ) :
    ∑ k, f k * transfer w a b c k
      = ∑ i, ∑ j, w i j * (a * f (lo i j) + b * f (hi i j) + c * f i) := by
  unfold transfer
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ k, f k * (w i j *
      (a * (if lo i j = k then 1 else 0) + b * (if hi i j = k then 1 else 0)
        + c * (if i = k then 1 else 0)))
      = w i j * a * (if lo i j = k then f k else 0) + w i j * b * (if hi i j = k then f k else 0)
        + w i j * c * (if i = k then f k else 0) := by
    intro k
    split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

/-- **Equation (7), pair by pair.**  Every ordered pair `(i, j)` of interacting classes moves the
mass `p_i p_j` out of class `i`, half of it to `⌊(i + j)/2⌋` and half to `⌈(i + j)/2⌉`. -/
theorem delta_eq_transfer (ε : ℕ) (p : Fin n → ℝ) (k : Fin n) :
    delta ε p k = transfer (meet ε p) (1 / 2) (1 / 2) (-1) k := by
  have h1 : ∀ i j : Fin n,
      (if (i : ℕ) + j = 2 * k ∧ Near ε i j then p i * p j else 0)
        + (if ((i : ℕ) + j = 2 * k + 1 ∨ (i : ℕ) + j + 1 = 2 * k) ∧ Near ε i j
            then 1 / 2 * (p i * p j) else 0)
      = meet ε p i j *
          (1 / 2 * (if lo i j = k then 1 else 0) + 1 / 2 * (if hi i j = k then 1 else 0)) := by
    intro i j
    have hlo : lo i j = k ↔ ((i : ℕ) + j) / 2 = k := Fin.ext_iff
    have hhi : hi i j = k ↔ ((i : ℕ) + j + 1) / 2 = k := Fin.ext_iff
    by_cases hN : Near ε i j
    · simp only [meet, hN, and_true, ite_true, hlo, hhi]
      split_ifs <;> first | (exfalso; omega) | ring1
    · simp only [meet, hN, and_false, ite_false]
      ring
  have h2 : p k * ∑ j, (if Near ε j k then p j else 0)
      = ∑ i, ∑ j, meet ε p i j * (if i = k then 1 else 0) := by
    have e : ∀ i : Fin n, ∑ j, meet ε p i j * (if i = k then 1 else 0)
        = if k = i then ∑ j, meet ε p k j else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik
        simp
      · have hki : ¬k = i := fun h => hik h.symm
        simp [hik, hki]
    simp_rw [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold meet
    by_cases h : Near ε j k
    · rw [ite_eq_left h, ite_eq_left (near_comm.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (near_comm.mp h')), mul_zero]
  unfold delta transfer
  rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 i j]
  ring

/-! ## 3. The simplex is preserved -/

/-- The masses of a round's changes cancel: nobody is created or lost. -/
theorem sum_delta (ε : ℕ) (p : Fin n → ℝ) : ∑ k, delta ε p k = 0 := by
  have h := sum_mul_transfer (meet ε p) (1 / 2) (1 / 2) (-1) (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  simp_rw [delta_eq_transfer, h]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  ring

/-- **The chain maps the simplex to itself.** -/
theorem step_mem_simplex (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) :
    step ε p ∈ simplex n := by
  refine ⟨fun k => ?_, ?_⟩
  · have hin1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) + j = 2 * k ∧ Near ε i j then p i * p j else 0) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (hp.1 i) (hp.1 j)
        · exact le_rfl
    have hin2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (if ((i : ℕ) + j = 2 * k + 1 ∨ (i : ℕ) + j + 1 = 2 * k) ∧ Near ε i j
          then 1 / 2 * (p i * p j) else 0) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (by norm_num) (mul_nonneg (hp.1 i) (hp.1 j))
        · exact le_rfl
    have hout : ∑ j, (if Near ε j k then p j else 0) ≤ 1 := by
      rw [← hp.2]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hp.1 j
    have hmul : p k * ∑ j, (if Near ε j k then p j else 0) ≤ p k := by
      calc p k * ∑ j, (if Near ε j k then p j else 0) ≤ p k * 1 :=
            mul_le_mul_of_nonneg_left hout (hp.1 k)
        _ = p k := mul_one _
    change 0 ≤ p k + delta ε p k
    unfold delta
    linarith
  · change ∑ k, (p k + delta ε p k) = 1
    rw [Finset.sum_add_distrib, sum_delta, hp.2, add_zero]

theorem iterate_step_mem_simplex (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) (t : ℕ) :
    (step ε)^[t] p ∈ simplex n := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_mem_simplex ε ih

/-! ## 4. Energy pays for movement -/

/-- For two classes at distance at least two, replacing them by the two classes around their
midpoint lowers the sum of squares by at least two:
`a² + b² − ⌊(a+b)/2⌋² − ⌈(a+b)/2⌉² ≥ 2`. -/
theorem two_le_sq_drop (a b : ℕ) (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 - (((a + b) / 2 : ℕ) : ℝ) ^ 2
      - (((a + b + 1) / 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, a + b = 2 * m ∨ a + b = 2 * m + 1 := ⟨(a + b) / 2, by omega⟩
  · have h1 : (a + b) / 2 = m := by omega
    have h2 : (a + b + 1) / 2 = m := by omega
    have hab : (a : ℝ) + b = 2 * m := by exact_mod_cast hm
    have hsep : (a : ℝ) + 1 ≤ m ∨ (m : ℝ) + 1 ≤ a := by
      rcases h with h | h
      · left
        exact_mod_cast (by omega : a + 1 ≤ m)
      · right
        exact_mod_cast (by omega : m + 1 ≤ a)
    rw [h1, h2]
    have hb : (b : ℝ) = 2 * m - a := by linarith
    rw [hb]
    rcases hsep with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')]
  · have h1 : (a + b) / 2 = m := by omega
    have h2 : (a + b + 1) / 2 = m + 1 := by omega
    have hab : (a : ℝ) + b = 2 * m + 1 := by exact_mod_cast hm
    have hsep : (a : ℝ) + 1 ≤ m ∨ (m : ℝ) + 2 ≤ a := by
      rcases h with h | h
      · left
        exact_mod_cast (by omega : a + 1 ≤ m)
      · right
        exact_mod_cast (by omega : m + 2 ≤ a)
    rw [h1, h2]
    push_cast
    have hb : (b : ℝ) = 2 * m + 1 - a := by linarith
    rw [hb]
    rcases hsep with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')]

/-- **The energy identity.**  For every real vector `p`, the second moment before a round minus the
second moment after it equals the sum, over ordered pairs of interacting classes, of the meeting
rate times `i² − ½⌊(i+j)/2⌋² − ½⌈(i+j)/2⌉²`.  (Adding the
terms for `(i, j)` and `(j, i)` gives `p_i p_j (i² + j² − ⌊(i+j)/2⌋² − ⌈(i+j)/2⌉²)`.) -/
theorem energy_sub_energy_step (ε : ℕ) (p : Fin n → ℝ) :
    energy p - energy (step ε p)
      = ∑ i : Fin n, ∑ j : Fin n, meet ε p i j *
          (((i : ℕ) : ℝ) ^ 2 - 1 / 2 * ((lo i j : ℕ) : ℝ) ^ 2 - 1 / 2 * ((hi i j : ℕ) : ℝ) ^ 2) := by
  have h := sum_mul_transfer (meet ε p) (1 / 2) (1 / 2) (-1) (fun k : Fin n => ((k : ℕ) : ℝ) ^ 2)
  have hE : energy p - energy (step ε p) = -∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 * delta ε p k := by
    unfold energy step
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [delta_eq_transfer] at hE
  rw [hE, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The total meeting rate of a distribution, over ordered pairs of interacting classes. -/
noncomputable def activity (ε : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, meet ε p i j

theorem activity_nonneg (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) : 0 ≤ activity ε p :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => meet_nonneg ε hp i j

/-- **Every meeting costs energy.**  For `p` with nonnegative coordinates, the second moment falls
in one round by at least `activity ε p`, the total meeting rate. -/
theorem activity_le_energy_drop (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    activity ε p ≤ energy p - energy (step ε p) := by
  set g : Fin n → Fin n → ℝ := fun i j => meet ε p i j *
      (((i : ℕ) : ℝ) ^ 2 - 1 / 2 * ((lo i j : ℕ) : ℝ) ^ 2 - 1 / 2 * ((hi i j : ℕ) : ℝ) ^ 2)
    with hg
  have hS : energy p - energy (step ε p) = ∑ i, ∑ j, g i j := energy_sub_energy_step ε p
  have hS' : energy p - energy (step ε p) = ∑ i, ∑ j, g j i := by
    rw [hS, Finset.sum_comm]
  have hpair : ∀ i j : Fin n, 2 * meet ε p i j ≤ g i j + g j i := by
    intro i j
    have hsum : g i j + g j i = meet ε p i j *
        (((i : ℕ) : ℝ) ^ 2 + ((j : ℕ) : ℝ) ^ 2 - ((lo i j : ℕ) : ℝ) ^ 2
          - ((hi i j : ℕ) : ℝ) ^ 2) := by
      simp only [hg]
      rw [meet_comm ε p j i, lo_comm j i, hi_comm j i]
      ring
    rw [hsum]
    by_cases hN : Near ε i j
    · have h2 := two_le_sq_drop (i : ℕ) (j : ℕ) (by have := near_iff.mp hN; omega)
      have hm := meet_nonneg ε hp i j
      have hlo : ((lo i j : ℕ) : ℝ) = ((((i : ℕ) + j) / 2 : ℕ) : ℝ) := rfl
      have hhi : ((hi i j : ℕ) : ℝ) = ((((i : ℕ) + j + 1) / 2 : ℕ) : ℝ) := rfl
      rw [hlo, hhi, mul_comm 2]
      exact mul_le_mul_of_nonneg_left h2 hm
    · have h0 : meet ε p i j = 0 := by
        unfold meet
        rw [ite_eq_right hN]
      rw [h0]
      simp
  have h2 : 2 * activity ε p ≤ 2 * (energy p - energy (step ε p)) := by
    calc 2 * activity ε p = ∑ i, ∑ j, 2 * meet ε p i j := by
          unfold activity
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (g i j + g j i) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = 2 * (energy p - energy (step ε p)) := by
          simp_rw [Finset.sum_add_distrib]
          rw [← hS, ← hS']
          ring
  linarith

/-- For `p` with nonnegative coordinates, the distance moved in one round, in the
sum-of-absolute-values norm, is at most twice the total meeting rate `activity ε p`. -/
theorem sum_abs_step_sub_le_activity (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    ∑ k, |step ε p k - p k| ≤ 2 * activity ε p := by
  have hk : ∀ k, |step ε p k - p k| ≤ transfer (meet ε p) (1 / 2) (1 / 2) 1 k := by
    intro k
    have : step ε p k - p k = transfer (meet ε p) (1 / 2) (1 / 2) (-1) k := by
      rw [← delta_eq_transfer]
      unfold step
      ring
    rw [this]
    unfold transfer
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (meet_nonneg ε hp i j)]
    refine mul_le_mul_of_nonneg_left ?_ (meet_nonneg ε hp i j)
    split_ifs <;> exact abs_le.mpr ⟨by norm_num, by norm_num⟩
  have h := sum_mul_transfer (meet ε p) (1 / 2) (1 / 2) 1 (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  calc ∑ k, |step ε p k - p k| ≤ ∑ k, transfer (meet ε p) (1 / 2) (1 / 2) 1 k :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 2 * activity ε p := by
        rw [h]
        unfold activity
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Energy pays for movement.**  For `p` with nonnegative coordinates, the distance moved in one
round is at most twice the energy lost in that round: `‖step p − p‖₁ ≤ 2 (E(p) − E(step p))`. -/
theorem sum_abs_step_sub_le (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    ∑ k, |step ε p k - p k| ≤ 2 * (energy p - energy (step ε p)) :=
  (sum_abs_step_sub_le_activity ε hp).trans
    (mul_le_mul_of_nonneg_left (activity_le_energy_drop ε hp) (by norm_num))

theorem energy_nonneg {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) : 0 ≤ energy p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hp k)

/-- For `p` with nonnegative coordinates, one round does not increase the energy. -/
theorem energy_step_le (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    energy (step ε p) ≤ energy p := by
  have := activity_le_energy_drop ε hp
  have := activity_nonneg ε hp
  linarith

/-! ## 5. The fixed points (Theorem 3 of the paper) -/

/-- **The fixed points.**  A vector `p` of nonnegative masses (no normalisation is needed) is a
fixed point of the chain exactly when no two occupied classes interact: `p_k > 0` implies `p_m = 0` for every `m` with
`2 ≤ |k − m| ≤ ε`.  This is condition (8) of the paper. -/
theorem step_eq_self_iff (ε : ℕ) {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) :
    step ε p = p ↔ ∀ k m, 0 < p k → Near ε k m → p m = 0 := by
  constructor
  · intro hfix k m hk hN
    have hA : activity ε p ≤ 0 := by
      have := activity_le_energy_drop ε hp
      rw [hfix] at this
      linarith
    have hA0 : activity ε p = 0 := le_antisymm hA (activity_nonneg ε hp)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => meet_nonneg ε hp i j)).mp hA0 k (Finset.mem_univ k)
    have hkm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => meet_nonneg ε hp k j)).mp hrow m (Finset.mem_univ m)
    unfold meet at hkm
    rw [ite_eq_left hN] at hkm
    rcases mul_eq_zero.mp hkm with h | h
    · exact absurd h (ne_of_gt hk)
    · exact h
  · intro H
    have hm : ∀ i j, meet ε p i j = 0 := by
      intro i j
      unfold meet
      split_ifs with hN
      · rcases (hp i).lt_or_eq with hi | hi
        · rw [H i j hi hN, mul_zero]
        · rw [← hi, zero_mul]
      · rfl
    funext k
    change p k + delta ε p k = p k
    rw [delta_eq_transfer]
    unfold transfer
    simp [hm]

/-! ## 6. Convergence -/

/-- A continuous term stays continuous when it is switched on or off by a condition that does not
involve the distribution. -/
theorem continuous_ite_const (c : Prop) [Decidable c] {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Continuous fun p : Fin n → ℝ => if c then f p else 0 := by
  split_ifs
  · exact hf
  · exact continuous_const

/-- One round is a continuous map. -/
theorem continuous_step (ε : ℕ) : Continuous (step ε : (Fin n → ℝ) → Fin n → ℝ) := by
  refine continuous_pi fun k => ?_
  have hA : Continuous fun p : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + j = 2 * k ∧ Near ε i j then p i * p j else 0 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_ite_const _ (by fun_prop)
  have hB : Continuous fun p : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n,
      if ((i : ℕ) + j = 2 * k + 1 ∨ (i : ℕ) + j + 1 = 2 * k) ∧ Near ε i j
      then 1 / 2 * (p i * p j) else 0 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_ite_const _ (by fun_prop)
  have hC : Continuous fun p : Fin n → ℝ => ∑ j : Fin n, if Near ε j k then p j else 0 :=
    continuous_finsetSum _ fun j _ => continuous_ite_const _ (by fun_prop)
  exact (continuous_apply k).add ((hA.add hB).sub ((continuous_apply k).mul hC))

/-- Along an orbit that starts in the simplex, the `ℓ¹` distance between the states at times `t`
and `t + m` is at most twice the energy lost in between. -/
theorem sum_abs_iterate_sub_le (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) (t m : ℕ) :
    ∑ k, |(step ε)^[t + m] p k - (step ε)^[t] p k|
      ≤ 2 * (energy ((step ε)^[t] p) - energy ((step ε)^[t + m] p)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx := (iterate_step_mem_simplex ε hp (t + m)).1
    have hstep := sum_abs_step_sub_le ε hx
    rw [← Function.iterate_succ_apply' (step ε) (t + m) p] at hstep
    have htri : ∑ k, |(step ε)^[(t + m).succ] p k - (step ε)^[t] p k|
        ≤ ∑ k, |(step ε)^[(t + m).succ] p k - (step ε)^[t + m] p k|
          + ∑ k, |(step ε)^[t + m] p k - (step ε)^[t] p k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have : (step ε)^[(t + m).succ] p k - (step ε)^[t] p k
          = ((step ε)^[(t + m).succ] p k - (step ε)^[t + m] p k)
            + ((step ε)^[t + m] p k - (step ε)^[t] p k) := by
        ring
      rw [this]
      exact abs_add_le _ _
    change ∑ k, |(step ε)^[(t + m).succ] p k - (step ε)^[t] p k|
      ≤ 2 * (energy ((step ε)^[t] p) - energy ((step ε)^[(t + m).succ] p))
    linarith

/-- **Lorenz's conjecture for the Deffuant–Weisbuch chain.**  For every number of classes `n`,
every nonnegative integer bound of confidence `ε` and every initial distribution `p` in the
simplex, the orbit
`p, step p, step (step p), …` of equation (7) converges; the limit `q` is again a distribution and
is a fixed point of the chain. -/
theorem deffuantWeisbuch_converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (step ε)^[t] p) atTop (𝓝 q) ∧ step ε q = q := by
  set x : ℕ → Fin n → ℝ := fun t => (step ε)^[t] p with hx
  have hmem : ∀ t, x t ∈ simplex n := fun t => iterate_step_mem_simplex ε hp t
  -- the length of the `t`-th step
  set d : ℕ → ℝ := fun t => ∑ k, |x (t + 1) k - x t k| with hd
  have hd0 : ∀ t, 0 ≤ d t := fun t => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hdE : ∀ t, d t ≤ 2 * (energy (x t) - energy (x (t + 1))) := by
    intro t
    have h := sum_abs_step_sub_le ε (hmem t).1
    rw [← Function.iterate_succ_apply' (step ε) t p] at h
    exact h
  -- the total length of the path is at most twice the initial energy
  have hsum : Summable d := by
    refine summable_of_sum_range_le (c := 2 * energy (x 0)) hd0 fun T => ?_
    calc ∑ t ∈ Finset.range T, d t
        ≤ ∑ t ∈ Finset.range T, 2 * (energy (x t) - energy (x (t + 1))) :=
          Finset.sum_le_sum fun t _ => hdE t
      _ = 2 * (energy (x 0) - energy (x T)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ 2 * energy (x 0) := by
          have := energy_nonneg (hmem T).1
          linarith
  have hdist : ∀ t, dist (x t) (x (t + 1)) ≤ d t := by
    intro t
    refine (dist_pi_le_iff (hd0 t)).2 fun k => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact Finset.single_le_sum (f := fun k => |x (t + 1) k - x t k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun t => dist_nonneg) hdist hsum)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨q, ?_, hq, ?_⟩
  · exact (isClosed_simplex n).mem_of_tendsto hq (Filter.Eventually.of_forall hmem)
  · exact isFixedPt_of_tendsto_iterate hq (continuous_step ε).continuousAt

/-- **Distance to the limit.**  If `p` is in the simplex and its orbit converges to `q`, then at
every time `t` the
`ℓ¹` distance from the state to the limit is at most twice the energy still to be lost. -/
theorem sum_abs_limit_sub_iterate_le (ε : ℕ) {p q : Fin n → ℝ} (hp : p ∈ simplex n)
    (hq : Tendsto (fun t : ℕ => (step ε)^[t] p) atTop (𝓝 q)) (t : ℕ) :
    ∑ k, |q k - (step ε)^[t] p k| ≤ 2 * (energy ((step ε)^[t] p) - energy q) := by
  have hq' : Tendsto (fun m : ℕ => (step ε)^[t + m] p) atTop (𝓝 q) := by
    have := (tendsto_add_atTop_iff_nat t).mpr hq
    simpa [add_comm] using this
  have hL : Continuous fun v : Fin n → ℝ => ∑ k, |v k - (step ε)^[t] p k| :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).sub continuous_const).abs
  have hE : Continuous fun v : Fin n → ℝ => energy v := by
    unfold energy
    exact continuous_finsetSum _ fun k _ => by fun_prop
  have hR : Continuous fun v : Fin n → ℝ => 2 * (energy ((step ε)^[t] p) - energy v) :=
    continuous_const.mul (continuous_const.sub hE)
  exact le_of_tendsto_of_tendsto' (hL.continuousAt.tendsto.comp hq')
    (hR.continuousAt.tendsto.comp hq') fun m => sum_abs_iterate_sub_le ε hp t m

/-! ## 7. The chain as a quadratic stochastic operator -/

/-- The chain as a quadratic stochastic operator of `OpinionGrid.Operators`: an
individual of class `i` who meets one of class `j` moves to `⌊(i+j)/2⌋` or `⌈(i+j)/2⌉` with
probability one half each if the two classes interact, and otherwise stays put.  (For a pair that
does not interact the "offspring" is of class `i` or `j` with probability one half each, which is
the symmetric way of saying that neither moves.) -/
noncomputable def qso (n ε : ℕ) : QSO n where
  P i j k :=
    if Near ε i j then
      1 / 2 * (if lo i j = k then 1 else 0) + 1 / 2 * (if hi i j = k then 1 else 0)
    else 1 / 2 * (if i = k then 1 else 0) + 1 / 2 * (if j = k then 1 else 0)
  symm i j k := by
    by_cases h : Near ε i j
    · have h' : Near ε j i := near_comm.mp h
      simp only [h, h', ite_true]
      rw [lo_comm j i, hi_comm j i]
    · have h' : ¬Near ε j i := fun h' => h (near_comm.mp h')
      simp only [h, h', ite_false]
      ring
  nonneg i j k := by
    split_ifs <;> norm_num
  sum_one i j := by
    by_cases h : Near ε i j
    · simp only [h, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ]
      norm_num
    · simp only [h, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ]
      norm_num

/-- On vectors of total mass one, the quadratic stochastic operator `qso n ε` is one round of
equation (7). -/
theorem qso_op_eq_step (ε : ℕ) {p : Fin n → ℝ} (hp : ∑ k, p k = 1) :
    (qso n ε).op p = step ε p := by
  funext k
  change ∑ i, ∑ j, (qso n ε).P i j k * p i * p j = p k + delta ε p k
  rw [delta_eq_transfer]
  unfold transfer
  -- split every coefficient into the transfer part and a remainder
  have h1 : ∀ i j : Fin n, (qso n ε).P i j k * p i * p j
      = meet ε p i j * (1 / 2 * (if lo i j = k then 1 else 0)
          + 1 / 2 * (if hi i j = k then 1 else 0) + -1 * (if i = k then 1 else 0))
        + (1 / 2 * ((if i = k then p i else 0) * p j) + 1 / 2 * (p i * (if j = k then p j else 0)))
        + (1 / 2 * (meet ε p i j * (if i = k then 1 else 0))
            - 1 / 2 * (meet ε p i j * (if j = k then 1 else 0))) := by
    intro i j
    by_cases h : Near ε i j
    · simp only [qso, meet, h, ite_true]
      split_ifs <;> ring
    · simp only [qso, meet, h, ite_false]
      split_ifs <;> ring
  -- the remainder: everybody keeps their class
  have h2 : (∑ i, ∑ j, 1 / 2 * ((if i = k then p i else 0) * p j))
      + (∑ i, ∑ j, 1 / 2 * (p i * (if j = k then p j else 0))) = p k := by
    have ha : ∑ i, (if i = k then p i else 0) = p k := by
      rw [Finset.sum_ite_eq' Finset.univ k p]
      simp
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ha, hp]
    ring
  -- the correction cancels by symmetry
  have h3 : ∑ i, ∑ j, (1 / 2 * (meet ε p i j * (if i = k then 1 else 0))
      - 1 / 2 * (meet ε p i j * (if j = k then 1 else 0))) = 0 := by
    have hswap : ∑ i, ∑ j, meet ε p i j * (if j = k then (1 : ℝ) else 0)
        = ∑ i, ∑ j, meet ε p i j * (if i = k then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [meet_comm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hswap]
    ring
  simp_rw [h1, Finset.sum_add_distrib]
  rw [h2, h3]
  ring

theorem qso_iterate_op_eq (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) (t : ℕ) :
    (qso n ε).op^[t] p = (step ε)^[t] p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact qso_op_eq_step ε (iterate_step_mem_simplex ε hp t).2

/-- **The Deffuant–Weisbuch operator is regular**, in the sense of
`OpinionGrid.Operators`: every trajectory that starts in the simplex converges.
The energy estimate gives this conclusion for every `n`. -/
theorem qso_regular (n ε : ℕ) : (qso n ε).Regular := by
  intro p hp
  obtain ⟨q, -, hq, -⟩ := deffuantWeisbuch_converges n ε p hp
  refine ⟨q, ?_⟩
  simp_rw [qso_iterate_op_eq ε hp]
  exact hq

/-! ## 8. The transition matrix of §3.2 of the paper

The paper defines the chain as `p(t + 1) = p(t) B(p(t))` with the matrix `B^DW` below, and says
that equation (7) is what one gets by "simply calculating".  This section checks that claim. -/

/-- `p_m` for an integer label `m`, with the paper's convention `p_m = 0` when `m` is not a
class.  The bound on the index is given as an explicit term, not found by a tactic, so that the
definition elaborates to the same term wherever it is written out. -/
noncomputable def massAt (p : Fin n → ℝ) (m : ℤ) : ℝ :=
  if h : 0 ≤ m ∧ m < (n : ℤ) then p ⟨m.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0

/-- `π^i_m` of §3.2: the mass at label `m` if `|i − m| ≤ ε`, and zero otherwise. -/
noncomputable def confident (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) (m : ℤ) : ℝ :=
  if |(i : ℤ) - m| ≤ (ε : ℤ) then massAt p m else 0

/-- The off-diagonal entry of `B^DW`:
`B_ij = π^i_{2j−i−1} / 2 + π^i_{2j−i} + π^i_{2j−i+1} / 2`. -/
noncomputable def offDiag (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  confident ε p i (2 * (j : ℤ) - (i : ℤ) - 1) / 2
    + confident ε p i (2 * (j : ℤ) - (i : ℤ))
    + confident ε p i (2 * (j : ℤ) - (i : ℤ) + 1) / 2

/-- The Deffuant–Weisbuch transition matrix `B^DW(p, ε)` of §3.2: the entries above off the
diagonal, and `q_i = 1 − ∑_{j ≠ i} B_ij` on it. -/
noncomputable def transitionMatrix (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 - ∑ l ∈ Finset.univ.erase i, offDiag ε p i l else offDiag ε p i j

/-- The mass of class `x` if it is within the bound of confidence of class `i`. -/
noncomputable def within (ε : ℕ) (p : Fin n → ℝ) (i x : Fin n) : ℝ :=
  if |(i : ℤ) - (x : ℤ)| ≤ (ε : ℤ) then p x else 0

theorem massAt_eq_sum (p : Fin n → ℝ) (m : ℤ) :
    massAt p m = ∑ x : Fin n, if (x : ℤ) = m then p x else 0 := by
  unfold massAt
  split_ifs with h
  · have hlt : m.toNat < n := by omega
    rw [Finset.sum_eq_single (⟨m.toNat, hlt⟩ : Fin n)]
    · have e : (((⟨m.toNat, hlt⟩ : Fin n) : ℕ) : ℤ) = m := by
        change ((m.toNat : ℕ) : ℤ) = m
        omega
      rw [ite_eq_left e]
    · intro x _ hx
      refine ite_eq_right fun hxm => hx (Fin.ext ?_)
      change (x : ℕ) = m.toNat
      omega
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · symm
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hxm => ?_
    have := x.isLt
    omega

theorem confident_eq_sum (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) (m : ℤ) :
    confident ε p i m = ∑ x : Fin n, if (x : ℤ) = m then within ε p i x else 0 := by
  unfold confident
  by_cases hc : |(i : ℤ) - m| ≤ (ε : ℤ)
  · rw [ite_eq_left hc, massAt_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : ℤ) = m
    · rw [ite_eq_left hx, ite_eq_left hx]
      unfold within
      rw [ite_eq_left (by rw [hx]; exact hc)]
    · rw [ite_eq_right hx, ite_eq_right hx]
  · rw [ite_eq_right hc]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : (x : ℤ) = m
    · rw [ite_eq_left hx]
      unfold within
      rw [ite_eq_right (by rw [hx]; exact hc)]
    · rw [ite_eq_right hx]

/-- An off-diagonal entry, read as a meeting: an individual of class `i` meets a class `x` within
the bound of confidence and moves to `⌊(i+x)/2⌋` or `⌈(i+x)/2⌉` with probability one half each. -/
theorem offDiag_eq_sum (ε : ℕ) (p : Fin n → ℝ) (i j : Fin n) :
    offDiag ε p i j = ∑ x, within ε p i x *
      (1 / 2 * (if lo i x = j then 1 else 0) + 1 / 2 * (if hi i x = j then 1 else 0)) := by
  unfold offDiag
  rw [confident_eq_sum, confident_eq_sum, confident_eq_sum, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hlo : lo i x = j ↔ ((i : ℕ) + x) / 2 = j := Fin.ext_iff
  have hhi : hi i x = j ↔ ((i : ℕ) + x + 1) / 2 = j := Fin.ext_iff
  simp only [hlo, hhi]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Pairs of equal or adjacent classes have no net effect: with the coefficients of the chain, the
transfer driven by "within the bound of confidence" equals the one driven by "interacting". -/
theorem transfer_within_eq (ε : ℕ) (p : Fin n → ℝ) (k : Fin n) :
    transfer (fun i x => p i * within ε p i x) (1 / 2) (1 / 2) (-1) k
      = transfer (meet ε p) (1 / 2) (1 / 2) (-1) k := by
  -- the rate of pairs within the bound that do not interact: equal or adjacent classes
  set u : Fin n → Fin n → ℝ := fun i x =>
    if ¬Near ε i x ∧ |(i : ℤ) - (x : ℤ)| ≤ (ε : ℤ) then p i * p x else 0 with hu
  have husymm : ∀ i x, u i x = u x i := by
    intro i x
    have hnear : Near ε i x ↔ Near ε x i := near_comm
    have habs : |(i : ℤ) - (x : ℤ)| = |(x : ℤ) - (i : ℤ)| := abs_sub_comm _ _
    simp only [hu, hnear, habs, mul_comm (p i) (p x)]
  have e : ∀ i x : Fin n, p i * within ε p i x *
      (1 / 2 * (if lo i x = k then 1 else 0) + 1 / 2 * (if hi i x = k then 1 else 0)
        + -1 * (if i = k then 1 else 0))
      = meet ε p i x *
          (1 / 2 * (if lo i x = k then 1 else 0) + 1 / 2 * (if hi i x = k then 1 else 0)
            + -1 * (if i = k then 1 else 0))
        + (1 / 2 * (u i x * (if x = k then 1 else 0))
            - 1 / 2 * (u i x * (if i = k then 1 else 0))) := by
    intro i x
    by_cases hN : Near ε i x
    · have hC : |(i : ℤ) - (x : ℤ)| ≤ (ε : ℤ) := hN.2
      simp only [hu, within, meet, hN, hC, not_true_eq_false, false_and, ite_true, ite_false]
      ring
    · by_cases hC : |(i : ℤ) - (x : ℤ)| ≤ (ε : ℤ)
      · have hadj : (i : ℕ) ≤ x + 1 ∧ (x : ℕ) ≤ i + 1 := by
          have h1 := mt near_iff.mpr hN
          rw [abs_le] at hC
          omega
        have hlo : lo i x = k ↔ ((i : ℕ) + x) / 2 = k := Fin.ext_iff
        have hhi : hi i x = k ↔ ((i : ℕ) + x + 1) / 2 = k := Fin.ext_iff
        have hik : i = k ↔ (i : ℕ) = k := Fin.ext_iff
        have hxk : x = k ↔ (x : ℕ) = k := Fin.ext_iff
        simp only [hu, within, meet, hN, hC, not_false_eq_true, and_self, ite_true, ite_false,
          hlo, hhi, hik, hxk]
        split_ifs <;> first | (exfalso; omega) | ring1
      · simp only [hu, within, meet, hN, hC, and_false, ite_false]
        ring
  have hz : ∑ i, ∑ x, (1 / 2 * (u i x * (if x = k then 1 else 0))
      - 1 / 2 * (u i x * (if i = k then 1 else 0))) = 0 := by
    have hswap : ∑ i, ∑ x, u i x * (if x = k then (1 : ℝ) else 0)
        = ∑ i, ∑ x, u i x * (if i = k then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      rw [husymm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hswap]
    ring
  unfold transfer
  simp_rw [e, Finset.sum_add_distrib]
  rw [hz, add_zero]

/-- The entries `offDiag ε p i l` of a row, summed over all `l` (the diagonal position included),
add up to the mass within the bound of confidence of `i`. -/
theorem sum_offDiag (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) :
    ∑ l, offDiag ε p i l = ∑ x, within ε p i x := by
  simp_rw [offDiag_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **The matrix chain is equation (7).**  For every vector `p`, the row vector `p B^DW(p, ε)` is
`p + Δp` with `Δp` given by equation (7). -/
theorem sum_mul_transitionMatrix (ε : ℕ) (p : Fin n → ℝ) (k : Fin n) :
    ∑ i, p i * transitionMatrix ε p i k = step ε p k := by
  -- separate the diagonal entry
  have hA : ∑ i, p i * transitionMatrix ε p i k
      = p k + ∑ i, p i * offDiag ε p i k - p k * ∑ l, offDiag ε p k l := by
    have e : ∀ i, p i * transitionMatrix ε p i k = p i * offDiag ε p i k
        + (if k = i then
            p k * (1 - ∑ l ∈ Finset.univ.erase k, offDiag ε p k l) - p k * offDiag ε p k k
          else 0) := by
      intro i
      unfold transitionMatrix
      by_cases h : i = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · have h' : ¬k = i := fun e => h e.symm
        rw [ite_eq_right h, ite_eq_right h', add_zero]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
    ring
  have hB := sum_offDiag ε p k
  -- so the matrix chain is a transfer
  have hC : ∑ i, p i * offDiag ε p i k - p k * ∑ x, within ε p k x
      = transfer (fun i x => p i * within ε p i x) (1 / 2) (1 / 2) (-1) k := by
    have e1 : ∀ i x : Fin n, p i * within ε p i x *
        (1 / 2 * (if lo i x = k then 1 else 0) + 1 / 2 * (if hi i x = k then 1 else 0)
          + -1 * (if i = k then 1 else 0))
        = p i * (within ε p i x *
            (1 / 2 * (if lo i x = k then 1 else 0) + 1 / 2 * (if hi i x = k then 1 else 0)))
          - (if k = i then p k * within ε p k x else 0) := by
      intro i x
      by_cases h : i = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · have h' : ¬k = i := fun e => h e.symm
        rw [ite_eq_right h, ite_eq_right h']
        ring
    have e2 : ∑ i, ∑ x, (if k = i then p k * within ε p k x else 0)
        = p k * ∑ x, within ε p k x := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]
    unfold transfer
    simp_rw [e1, Finset.sum_sub_distrib]
    rw [e2]
    simp_rw [offDiag_eq_sum, Finset.mul_sum]
  change ∑ i, p i * transitionMatrix ε p i k = p k + delta ε p k
  rw [hA, hB, delta_eq_transfer, ← transfer_within_eq, ← hC]
  ring

/-- Every row of the transition matrix sums to one. -/
theorem sum_transitionMatrix (ε : ℕ) (p : Fin n → ℝ) (i : Fin n) :
    ∑ j, transitionMatrix ε p i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i, transitionMatrix ε p i j = offDiag ε p i j := by
    intro j hj
    unfold transitionMatrix
    rw [ite_eq_right (fun e => (Finset.ne_of_mem_erase hj) e.symm)]
  rw [Finset.sum_congr rfl h]
  unfold transitionMatrix
  rw [ite_eq_left rfl]
  ring

/-- On the simplex the entries of the transition matrix are nonnegative, so with
`sum_transitionMatrix` it is a stochastic matrix. -/
theorem transitionMatrix_nonneg (ε : ℕ) {p : Fin n → ℝ} (hp : p ∈ simplex n) (i j : Fin n) :
    0 ≤ transitionMatrix ε p i j := by
  have hw : ∀ i x : Fin n, 0 ≤ within ε p i x := by
    intro i x
    unfold within
    split_ifs
    · exact hp.1 x
    · exact le_rfl
  have hoff : ∀ i j : Fin n, 0 ≤ offDiag ε p i j := by
    intro i j
    rw [offDiag_eq_sum]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hw i x) ?_
    split_ifs <;> norm_num
  unfold transitionMatrix
  split_ifs with h
  · have h1 : ∑ l ∈ Finset.univ.erase i, offDiag ε p i l ≤ ∑ l, offDiag ε p i l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun l _ _ => hoff i l
    have h3 : ∑ x, within ε p i x ≤ 1 := by
      rw [← hp.2]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold within
      split_ifs
      · exact le_rfl
      · exact hp.1 x
    have h2 := sum_offDiag ε p i
    linarith
  · exact hoff i j

/-- One round of the chain as the paper defines it, equations (3) and (4):
`p(t + 1) = p(t) B^DW(p(t), ε)`, a row vector times the transition matrix. -/
noncomputable def matrixStep (ε : ℕ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, p i * transitionMatrix ε p i k

theorem matrixStep_eq_step (ε : ℕ) : (matrixStep ε : (Fin n → ℝ) → Fin n → ℝ) = step ε :=
  funext fun p => funext fun k => sum_mul_transitionMatrix ε p k

/-- **Lorenz's conjecture, for the chain exactly as the paper defines it.**  For every number of
classes `n`, every nonnegative integer bound of confidence `ε` and every initial distribution `p`
in the simplex, the
interactive Markov chain `p(t + 1) = p(t) B^DW(p(t), ε)` converges, and its limit is a distribution
that the chain leaves fixed. -/
theorem deffuantWeisbuch_matrix_chain_converges (n ε : ℕ) (p : Fin n → ℝ) (hp : p ∈ simplex n) :
    ∃ q ∈ simplex n,
      Tendsto (fun t : ℕ => (matrixStep ε)^[t] p) atTop (𝓝 q) ∧ matrixStep ε q = q := by
  rw [matrixStep_eq_step]
  exact deffuantWeisbuch_converges n ε p hp

end OpinionGrid
