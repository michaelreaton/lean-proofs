import Peres.PeresTrial

/-! # Completeness of the threshold game under independent quantum play -/

noncomputable section
namespace Peres.Game
open scoped Kronecker
variable {n : ℕ} {ρ : Op (Q × Q)} {A B : Q → Op Q} {Y : Op Q}

def accept (z : Vec n Round) :=
  win (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2.1) (fun i => (z i).2.2.2)

/-- Sum over transcripts. Each pair of question strings has probability 6⁻ⁿ. -/
def quantumWin (σ : Op (Vec n Q × Vec n Q))
    (M : Vec n Q → Vec n Bool → Op (Vec n Q)) (N : Vec n Bool → Vec n Q → Op (Vec n Q)) :=
  ∑ z : Vec n Round, born σ
    (M (fun i => (z i).1) (fun i => (z i).2.2.1) ⊗ₖ
     N (fun i => (z i).2.1) (fun i => (z i).2.2.2)) / 6^n * accept z

def playA (A : Q → Op Q) (x : Vec n Q) (a : Vec n Bool) := tensor fun i => left A (x i) (a i)
def playB (B : Q → Op Q) (Y : Op Q) (y : Vec n Bool) (b : Vec n Q) :=
  tensor fun i => right B Y (y i) (b i)

theorem quantum_law (h : Density ρ) (t : Tests A B Y) :
    quantumWin (copies n ρ) (playA A) (playB B Y) = ((trial h t).iid n).E accept := by
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold playA playB
  rw [born_tensor h.1 _ _ (fun i => (left_ok t _).1 _) (fun i => (right_ok t _).1 _)]
  simp [Law.iid, trial, prob, Finset.prod_div_distrib]

theorem quantum_large (h : Density ρ) (t : Tests A B Y)
    (hs : (265264339939 : ℝ) / 10^15 < score (experiment A B Y ρ))
    {ε : ℝ} (hε : 0 < ε) (hn : 10^11 / ε < n) :
    1 - ε < quantumWin (copies n ρ) (playA A) (playB B Y) := by
  let m := trial h t
  have hm : (13 : ℝ) / 100000 ≤ m.E points := by
    unfold m
    rw [mean]
    linarith
  have v := m.variance (fun _ : Fin n => points) (C := 3) (fun _ _ => pay_bound _ _ _ _)
  have e (z : Vec n Round) : (n : ℝ)^2 * (1 - accept z) ≤
      10^10 * (∑ i, (points (z i) - m.E points))^2 := by
    change (n : ℝ)^2 * (1 - if n / (10000 : ℝ) ≤ ∑ i, points (z i) then 1 else 0) ≤ _
    split
    · rw [sub_self, mul_zero]; positivity
    · rename_i hl
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sub_zero]
      have ht : (n : ℝ) ≤ 100000 * (n * m.E points - ∑ i, points (z i)) := by
        linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) ht 2]
  have u := (m.iid n).mono e
  rw [Law.scale, Law.sub, Law.const, Law.scale] at u
  rw [quantum_law h t]
  change 1 - ε < (m.iid n).E accept
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have he := (div_lt_iff₀ hε).mp hn
  by_contra! bad
  linarith [mul_le_mul_of_nonneg_left bad (sq_nonneg (n : ℝ)), mul_lt_mul_of_pos_left he hn']

end Peres.Game
