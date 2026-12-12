import SixCell.SixCellStatement

/-!
# The four-dimensional Delsarte inequality via binary forms

We prove positivity directly, without invoking any harmonic analysis.
The symmetric power of a two-by-two matrix acts by linear substitution.
Its trace satisfies a two-term recursion, and a binomial identity expresses
each diagonal entry for a Gram matrix as a positive kernel.
-/

noncomputable section
namespace SixCell
open Finset Polynomial ComplexConjugate

/-- Chebyshev U with argument divided by two. -/
def zonal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => t * zonal (n+1) t - zonal n t

namespace Binary

def lin (a b : ℂ) : ℂ[X] := C a * X + C b

def entry (a b c d : ℂ) (i j : ℕ) : ℂ :=
  (lin a b ^ i * lin c d ^ j).coeff i

def tr (a b c d : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n+1), entry a b c d i (n-i)

variable (a b c d : ℂ)

theorem left (j : ℕ) : entry a b c d 0 j = d^j := by
  simp [entry, lin, coeff_zero_eq_eval_zero]

theorem right (i : ℕ) : entry a b c d (i+1) 0 = a * entry a b c d i 0 := by
  simp only [entry, pow_zero, mul_one, pow_succ, lin, mul_add, ← mul_assoc,
    coeff_add, coeff_mul_X, coeff_mul_C]
  have h : (C a * X + C b : ℂ[X]).natDegree ≤ 1 := by compute_degree
  have z : ((C a * X + C b : ℂ[X]) ^ i).coeff (i+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; nlinarith)
  rw [z]
  ring

theorem rec_entry (i j : ℕ) :
    entry a b c d (i+1) (j+1) =
    a * entry a b c d i (j+1) + d * entry a b c d (i+1) j -
      (a*d - b*c) * entry a b c d i j := by
  have e : lin a b ^ (i+1) * lin c d ^ (j+1) =
      C a * (X * (lin a b ^ i * lin c d ^ (j+1))) +
      C d * (lin a b ^ (i+1) * lin c d ^ j) -
      C (a*d - b*c) * (X * (lin a b ^ i * lin c d ^ j)) := by
    simp only [pow_succ, map_sub, map_mul, lin]
    ring
  unfold entry
  rw [e, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_mul, coeff_X_mul]

theorem rec_tr (n : ℕ) : tr a b c d (n+2) =
    (a+d) * tr a b c d (n+1) - (a*d-b*c) * tr a b c d n := by
  have e : ∀ m, tr a b c d (m+1) =
      (∑ i ∈ range (m+1), entry a b c d (i+1) (m-i)) + d^(m+1) := by
    intro m
    rw [tr, sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, left]
  rw [add_mul, e (n+1), sum_range_succ, Nat.sub_self, right, pow_succ,
    show a * tr a b c d (n+1) =
      a * ((∑ i ∈ range (n+1), entry a b c d i (n+1-i)) + entry a b c d (n+1) 0) by
        rw [tr, sum_range_succ, Nat.sub_self], e n]
  unfold tr
  simp only [mul_add, mul_sum]
  have h : (∑ i ∈ range (n+1), entry a b c d (i+1) (n+1-i)) =
      (∑ i ∈ range (n+1), a * entry a b c d i (n+1-i)) +
      (∑ i ∈ range (n+1), d * entry a b c d (i+1) (n-i)) -
      ∑ i ∈ range (n+1), (a*d-b*c) * entry a b c d i (n-i) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)), rec_entry]
  rw [h]
  ring

theorem tr_zonal (t : ℝ) (ht : a+d = t) (hd : a*d-b*c = 1) (n : ℕ) :
    tr a b c d n = (zonal n t : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tr, left, zonal]
  | one =>
    rw [tr, sum_range_succ]
    simp [left, right, zonal, add_comm d, ht]
  | more n h k => rw [rec_tr, ht, hd, h, k, one_mul, zonal]; push_cast; rfl

/-- Extract the coefficient of X^i in the first variable of a binary form.
The second variable is represented by a scalar z. -/
theorem expand (p q : ℂ[X]) (n i : ℕ) (z : ℂ) :
    ((C z * p + q)^n).coeff i =
    ∑ k ∈ range (n+1), (n.choose k : ℂ) * (p^k * q^(n-k)).coeff i * z^k := by
  rw [add_pow, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← map_pow, mul_assoc (C _), ← map_natCast (C : ℂ →+* ℂ[X]),
    coeff_mul_C, coeff_C_mul]
  ring

/-- The matrix columns of a point of the three-sphere. -/
def u (x : V) : ℂ := x 0 + x 1 * Complex.I
def v (x : V) : ℂ := x 2 + x 3 * Complex.I
def w (x : V) : ℂ := -conj (v x)
def z (x : V) : ℂ := conj (u x)

def A (x y : V) := conj (u x) * u y + conj (v x) * v y
def B (x y : V) := conj (u x) * w y + conj (v x) * z y
def G (x y : V) := conj (w x) * u y + conj (z x) * v y
def D (x y : V) := conj (w x) * w y + conj (z x) * z y

def form (x : V) (n k : ℕ) := lin (u x) (w x) ^ k * lin (v x) (z x) ^ (n-k)

theorem diag (x y : V) (n i : ℕ) (hi : i ∈ range (n+1)) :
    (n.choose i : ℂ) * entry (A x y) (B x y) (G x y) (D x y) i (n-i) =
    ∑ k ∈ range (n+1), (n.choose k : ℂ) * conj ((form x n k).coeff i) *
      (form y n k).coeff i := by
  have e :
      (∑ j ∈ range (n+1),
        C ((n.choose j : ℂ) * (lin (A x y) (B x y)^j *
          lin (G x y) (D x y)^(n-j)).coeff i) * X^j) =
      ∑ k ∈ range (n+1), C ((n.choose k : ℂ) * (form y n k).coeff i) *
        (form x n k).map (starRingEnd ℂ) := by
    apply Polynomial.funext
    intro r
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← expand]
    have h : C r * lin (A x y) (B x y) + lin (G x y) (D x y) =
        C (r * conj (u x) + conj (w x)) * lin (u y) (w y) +
        C (r * conj (v x) + conj (z x)) * lin (v y) (z y) := by
      simp only [lin, A, B, G, D, map_add, map_mul]
      ring
    rw [h, add_pow, finsetSum_coeff]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul,
      ← map_natCast (C : ℂ →+* ℂ[X]), coeff_mul_C, coeff_C_mul]
    simp only [form, lin, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      map_C, map_X, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    ring
  have eq := congrArg (fun p : ℂ[X] => p.coeff i) e
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, hi, ↓reduceIte] at eq
  simp only [coeff_C_mul, coeff_map] at eq
  unfold entry
  rw [eq]
  refine sum_congr rfl fun k _ => ?_
  ring


theorem gramTrace (x y : V) : A x y + D x y = ((2 * inner ℝ x y : ℝ) : ℂ) := by
  simp only [A, D, w, z, u, v, map_neg, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem unitDet (x : V) (h : ‖x‖ = 1) : u x * z x - v x * w x = 1 := by
  have t := gramTrace x x
  rw [real_inner_self_eq_norm_sq, h] at t
  simp only [A, D, w, z, map_neg, starRingEnd_self_apply] at t
  push_cast at t
  unfold z w
  linear_combination t / 2

theorem gramDet (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    A x y * D x y - B x y * G x y = 1 := by
  calc
    _ = conj (u x * z x - v x * w x) * (u y * z y - v y * w y) := by
      simp only [A, B, G, D, map_sub, map_mul]
      ring
    _ = 1 := by rw [unitDet x hx, unitDet y hy, map_one, one_mul]

theorem pos_entry {ι : Type} [Fintype ι] (x : ι → V)
    (n i : ℕ) (hi : i ∈ range (n+1)) :
    0 ≤ (∑ l, ∑ m, entry (A (x l) (x m)) (B (x l) (x m))
      (G (x l) (x m)) (D (x l) (x m)) i (n-i)).re := by
  have hc : 0 < (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  apply nonneg_of_mul_nonneg_right _ hc
  rw [← Complex.re_ofReal_mul]
  push_cast
  simp_rw [mul_sum, diag _ _ n i hi]
  rw [show (∑ l, ∑ m, ∑ k ∈ range (n+1), (n.choose k : ℂ) *
      conj ((form (x l) n k).coeff i) * (form (x m) n k).coeff i) =
      ∑ k ∈ range (n+1), (n.choose k : ℂ) *
      conj (∑ l, (form (x l) n k).coeff i) * (∑ m, (form (x m) n k).coeff i) by
        simp only [map_sum, mul_sum, sum_mul]
        simp_rw [← sum_mul]
        simp only [sum_mul]
        rw [sum_comm (s := range (n+1)), sum_comm (s := univ)]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]]
  rw [Complex.re_sum]
  apply sum_nonneg
  intro k _
  rw [mul_assoc, Complex.conj_mul']
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

end Binary

open Binary

theorem zonal_pos {ι : Type} [Fintype ι] (x : ι → V) (hx : ∀ i, ‖x i‖ = 1) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, zonal n (2 * inner ℝ (x i) (x j)) := by
  have t (i j : ι) := tr_zonal _ _ _ _ _ (gramTrace (x i) (x j))
    (gramDet _ _ (hx i) (hx j)) n
  rw [← Complex.ofReal_re (∑ i, ∑ j, zonal n (2 * inner ℝ (x i) (x j)))]
  simp_rw [Complex.ofReal_sum, ← t, tr]
  conv_rhs =>
    arg 1
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm, Complex.re_sum]
  exact sum_nonneg (fun i hi => pos_entry x n i hi)

end SixCell
