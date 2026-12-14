import Peres.PeresTensor

/-! # Born probabilities of one play of the game -/

noncomputable section
namespace Peres.Game
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

def left (A : Q → Op Q) (x : Q) (a : Bool) : Op Q := if a then A x else 1 - A x
def right (B : Q → Op Q) (Y : Op Q) (y : Bool) (b : Q) : Op Q :=
  if y then ![Y, 1-Y, 0] b else B b

variable {ρ : Op (Q × Q)} {A B : Q → Op Q} {Y : Op Q}

theorem left_ok (h : Tests A B Y) (x : Q) : POVM (left A x) := by
  constructor
  · intro a
    cases a
    · exact (h.1 x).2
    · exact (h.1 x).1
  · simp [left]

theorem right_ok (h : Tests A B Y) (y : Bool) : POVM (right B Y y) := by
  cases y
  · exact ⟨h.2.1, h.2.2.1⟩
  constructor
  · intro b
    fin_cases b
    · exact h.2.2.2.1
    · exact h.2.2.2.2
    · exact PosSemidef.zero
  · simp [right, Fin.sum_univ_succ]

abbrev Round := Q × Bool × Bool × Q

def prob (ρ : Op (Q × Q)) (A B : Q → Op Q) (Y : Op Q)
    (x : Q) (y a : Bool) (b : Q) :=
  born ρ (left A x a ⊗ₖ right B Y y b)

theorem total (h : Density ρ) (t : Tests A B Y) (x : Q) (y : Bool) :
    ∑ a, ∑ b, prob ρ A B Y x y a b = 1 := by
  have he : (∑ a, ∑ b, left A x a ⊗ₖ right B Y y b) = (1 : Op (Q × Q)) := by
    calc
      _ = (∑ a, left A x a) ⊗ₖ (∑ b, right B Y y b) := by
        apply Matrix.ext
        intro i j
        simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by rw [(left_ok t x).2, (right_ok t y).2, one_kronecker_one]
  simp only [prob, born, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, he,
    mul_one, h.2, Complex.one_re]

def trial (h : Density ρ) (t : Tests A B Y) : Law Round where
  w z := prob ρ A B Y z.1 z.2.1 z.2.2.1 z.2.2.2 / 6
  nn z := div_nonneg (born_nn h.1 (((left_ok t _).1 _).kronecker
    ((right_ok t _).1 _))) (by norm_num)
  mass := by
    simp only [Round, Fintype.sum_prod_type, ← Finset.sum_div, total h t]
    norm_num [Q]

def points (z : Round) := pay z.1 z.2.1 z.2.2.1 z.2.2.2

theorem mean (h : Density ρ) (t : Tests A B Y) :
    (trial h t).E points = score (experiment A B Y ρ) / 2 := by
  have e (x : Q) : prob ρ A B Y x true false 0 =
      born ρ ((1 : Op Q) ⊗ₖ Y) - born ρ (A x ⊗ₖ Y) := by
    have u : ((1 : Op Q) - A x) ⊗ₖ Y = (1 : Op Q) ⊗ₖ Y - A x ⊗ₖ Y := by
      ext; simp [sub_mul]
    change born ρ (((1 : Op Q) - A x) ⊗ₖ Y) = _
    simp [born, u, mul_sub]
  have tern (x : Q) : (∑ a, ∑ b, prob ρ A B Y x false a b / 6 * pay x false a b) =
      -(born ρ (A x ⊗ₖ B x)) / 2 := by
    simp [pay, Finset.sum_ite_eq', prob, left, right]
    ring
  have bin (x : Q) : (∑ a, ∑ b, prob ρ A B Y x true a b / 6 * pay x true a b) =
      born ρ (A x ⊗ₖ Y) / 2 - born ρ ((1 : Op Q) ⊗ₖ Y) / 3 := by
    simp [pay, e]
    rw [show prob ρ A B Y x true true 0 = born ρ (A x ⊗ₖ Y) from rfl]
    ring
  have hx (x : Q) : (∑ y, ∑ a, ∑ b, prob ρ A B Y x y a b / 6 * pay x y a b) =
      born ρ (A x ⊗ₖ Y) / 2 - born ρ ((1 : Op Q) ⊗ₖ Y) / 3 +
        -(born ρ (A x ⊗ₖ B x)) / 2 := by rw [Fintype.sum_bool, bin, tern]
  simp only [Law.E, trial, points, Round, Fintype.sum_prod_type, hx]
  simp [score, experiment, Fin.sum_univ_succ]
  ring

end Peres.Game
