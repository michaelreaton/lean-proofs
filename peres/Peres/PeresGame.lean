import Peres.PeresMoments

/-!
# The parallel threshold game

Inputs are independent, Alice uniform on three labels and Bob uniform on
two. Alice answers a bit and Bob a label (0 means yes on his binary test).
The referee accepts iff the average payoff is at least 1/10000.

The sample size k in the proof is a moment order, not a restriction on the
game. Sample k Bob question strings against the same Alice question string.
If all k games succeed, Alice can do at least as well by optimizing each
coordinate against these k columns. Even this optimum has small mean.
-/

noncomputable section
namespace Peres.Game

def μ : Law Q := ⟨fun _ => 1/3, by intro; norm_num, by simp [Q]⟩
def ν : Law Bool := ⟨fun _ => 1/2, by intro; norm_num, by simp⟩

def pay (x : Q) (y a : Bool) (b : Q) : ℝ :=
  if y then
    if b = 0 then (if a then 1 else -2) else 0
  else if a ∧ b = x then -3 else 0

theorem pay_bound (x : Q) (y a : Bool) (b : Q) : |pay x y a b| ≤ 3 := by
  unfold pay
  split_ifs <;> norm_num

variable {n k : ℕ}
abbrev Vec (n : ℕ) (α : Type) := Fin n → α

def win (x : Vec n Q) (y a : Vec n Bool) (b : Vec n Q) : ℝ :=
  if n / (10000 : ℝ) ≤ ∑ i, pay (x i) (y i) (a i) (b i) then 1 else 0

def classicalWin (A : Vec n Q → Vec n Bool) (B : Vec n Bool → Vec n Q) : ℝ :=
  (μ.iid n).E fun x => (ν.iid n).E fun y => win x y (A x) (B y)

def sign (y : Bool) : ℝ := if y then 1 else -1

theorem column (f : Q → Bool) (y : Bool) (b : Q) :
    μ.E (fun x => pay x y (f x) b) ≤
      if f 0 ∧ f 1 ∧ f 2 then sign y else 0 := by
  simp [Law.E, μ, Fin.sum_univ_succ, pay, sign]
  cases y <;> fin_cases b <;> norm_num <;>
    cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> norm_num

def row (y : Vec k Bool) (b : Vec k Q) (x : Q) (a : Bool) :=
  ∑ j, pay x (y j) a (b j)

def best (y : Vec k Bool) (b : Vec k Q) (x : Q) :=
  max (row y b x true) (row y b x false)

def bias (y : Vec k Bool) : ℝ := max (∑ j, sign (y j)) 0

theorem best_mean (y : Vec k Bool) (b : Vec k Q) : μ.E (best y b) ≤ bias y := by
  let f (x : Q) := decide (row y b x false ≤ row y b x true)
  have he (x : Q) : best y b x = ∑ j, pay x (y j) (f x) (b j) := by
    change max _ _ = row y b x (f x)
    by_cases h : row y b x false ≤ row y b x true
    · simp [f, h]
    · simp [f, h, max_eq_right (le_of_not_ge h)]
  rw [μ.cong he, Law.sumE]
  refine (Finset.sum_le_sum (fun j _ => column f (y j) (b j))).trans ?_
  unfold bias
  by_cases h : f 0 ∧ f 1 ∧ f 2
  · simpa only [ite_eq_left h] using le_max_left (∑ j, sign (y j)) (0 : ℝ)
  · simp [h]

theorem abs_sum {f : Fin k → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ k * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

theorem best_bound (y : Vec k Bool) (b : Vec k Q) (x : Q) :
    |best y b x| ≤ k * 3 := by
  rcases max_choice (row y b x true) (row y b x false) with h | h <;>
    rw [best, h] <;> exact abs_sum fun _ => pay_bound _ _ _ _

theorem bias_bound (y : Vec k Bool) : |bias y| ≤ (k : ℝ) := by
  have h := abs_sum (f := fun j => sign (y j)) (c := 1) (by intro j; unfold sign; split <;> norm_num)
  rw [mul_one] at h
  exact abs_le.mpr ⟨by unfold bias; exact le_max_of_le_right (by simp),
    max_le (abs_le.mp h).2 (by simp)⟩

theorem bias_mean (hk : (k : ℝ) = 1000000000) :
    (ν.iid k).E bias ≤ 60000 := by
  have h : (ν.iid k).E (fun y => (∑ j, sign (y j))^2) = (k : ℝ) := by
    rw [ν.second (fun _ => sign) (by intro; norm_num [ν, Law.E, sign])]
    norm_num [ν, Law.E, sign]
  have ht : (ν.iid k).E (fun y => 100000 * bias y) ≤
      (ν.iid k).E (fun y => (∑ j, sign (y j))^2 + 5000000000) := by
    apply Law.mono
    intro y
    unfold bias
    rcases max_choice (∑ j, sign (y j)) (0 : ℝ) with he | he <;>
      rw [he] <;> nlinarith [sq_nonneg ((∑ j, sign (y j)) - 50000)]
  rw [Law.scale, Law.add, h, Law.const, hk] at ht
  linarith

end Peres.Game
