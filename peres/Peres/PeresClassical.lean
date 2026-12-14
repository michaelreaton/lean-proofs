import Peres.PeresGame

/-! # Classical soundness against arbitrary parallel strategies

If p is the probability of winning, Jensen bounds p^k by the probability
of winning against all k independently sampled Bob question strings.
Condition first on the array of Bob questions. The optimized score is a
sum of independent functions of Alice's coordinates. Its conditional mean
is bounded by another sum of independent variables on the array itself.
Two second moment bounds suffice.
-/

noncomputable section
namespace Peres.Game
variable {n k : ℕ}
variable (A : Vec n Q → Vec n Bool) (B : Vec n Bool → Vec n Q)

def grid (y : Vec n (Vec k Bool)) (x : Vec n Q) :=
  ∏ j, win x (fun i => y i j) (A x) (B fun i => y i j)

def opt (y : Vec n (Vec k Bool)) (i : Fin n) : Q → ℝ :=
  best (y i) fun j => B (fun l => y l j) i

theorem sample (k : ℕ) :
    classicalWin A B ^ k ≤ ((ν.iid k).iid n).E (fun y => (μ.iid n).E (grid A B y)) := by
  unfold classicalWin
  refine ((μ.iid n).jensen k _ (fun x => ?_)).trans ?_
  · apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg ((ν.iid n).nn z) (by simp only [win]; split <;> norm_num)
  · simp_rw [Law.power (ν.iid n)]
    rw [Law.comm, Law.transpose ν]
    exact le_rfl

theorem all_win {y : Vec n (Vec k Bool)} {x : Vec n Q} (hg : grid A B y x ≠ 0)
    (hk : (k : ℝ) = 1000000000) : 100000 * (n : ℝ) ≤ ∑ i, opt B y i (x i) := by
  have h (j : Fin k) : (n : ℝ) / 10000 ≤
      ∑ i, pay (x i) (y i j) (A x i) (B (fun l => y l j) i) := by
    by_contra hn
    exact hg (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [win, ite_eq_right hn]))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_comm (f := fun j i =>
    pay (x i) (y i j) (A x i) (B (fun l => y l j) i))] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk] at hs
  refine le_trans (by linarith : 100000 * (n : ℝ) ≤ 1000000000 * (n / (10000 : ℝ)))
    (hs.trans (Finset.sum_le_sum fun i _ => ?_))
  unfold opt best row
  cases A x i
  · exact le_max_right _ _
  · exact le_max_left _ _

def fluct (y : Vec n (Vec k Bool)) (x : Vec n Q) :=
  ∑ i, (opt B y i (x i) - μ.E (opt B y i))

def excess (y : Vec n (Vec k Bool)) :=
  ∑ i, (bias (y i) - (ν.iid k).E bias)

theorem grid_bound (y : Vec n (Vec k Bool)) (x : Vec n Q) (hk : (k : ℝ) = 1000000000) :
    (n : ℝ)^2 * grid A B y x ≤ (fluct B y x)^2 + (excess y)^2 := by
  by_cases hg : grid A B y x = 0
  · rw [hg, mul_zero]; positivity
  have hw := all_win A B hg hk
  have he : ∑ i, μ.E (opt B y i) ≤ ∑ i, bias (y i) :=
    Finset.sum_le_sum fun i _ => best_mean _ _
  have hu : (n : ℝ) ≤ (fluct B y x + excess y) / 2 := by
    simp only [fluct, excess, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (bias_mean hk) (Nat.cast_nonneg (α := ℝ) n)]
  have ht : grid A B y x ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j _ => ?_) (fun j _ => ?_) <;> unfold win <;>
      split <;> norm_num
  refine (mul_le_of_le_one_right (sq_nonneg (n : ℝ)) ht).trans ?_
  nlinarith [sq_nonneg (fluct B y x - excess y), sq_le_sq' (by linarith : -((fluct B y x +
    excess y) / 2) ≤ (n : ℝ)) hu]

theorem classical_moment (hk : (k : ℝ) = 1000000000) :
    (n : ℝ)^2 * classicalWin A B ^ k ≤ n * (10 * (k : ℝ)^2) := by
  refine (mul_le_mul_of_nonneg_left (sample A B k) (sq_nonneg (n : ℝ))).trans ?_
  rw [← Law.scale]
  have hv (y : Vec n (Vec k Bool)) :
      (n : ℝ)^2 * (μ.iid n).E (grid A B y) ≤ n * ((k : ℝ)*3)^2 + (excess y)^2 := by
    rw [← Law.scale]
    refine (Law.mono _ (fun x => grid_bound A B y x hk)).trans ?_
    rw [Law.add, Law.const]
    exact add_le_add_left (μ.variance (opt B y) (fun i x => best_bound _ _ _)) _
  refine (Law.mono _ hv).trans ?_
  rw [Law.add, Law.const]
  have hb : ((ν.iid k).iid n).E (fun y => (excess y)^2) ≤ n * (k : ℝ)^2 :=
    (ν.iid k).variance (fun _ : Fin n => bias) (fun _ z => bias_bound z)
  linarith

theorem classical_small {ε : ℝ} (hε : 0 < ε) (hk : (k : ℝ) = 1000000000)
    (hn : 10 * (k : ℝ)^2 / ε^k < n) : classicalWin A B < ε := by
  have hp := (div_lt_iff₀ (pow_pos hε k)).mp hn
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  by_contra! hh
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hh k) (sq_nonneg (n : ℝ))
  linarith [classical_moment A B hk, mul_lt_mul_of_pos_left hp hn']

end Peres.Game
