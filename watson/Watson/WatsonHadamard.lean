import Watson.WatsonHoles
import Mathlib.Tactic.Linarith

/-!
# The four-letter obstruction to deleting centers

Two missing words must have even Hamming distance. On a four-letter
alphabet the matrix with diagonal 1 and off-diagonal -1 is Hadamard.
Orthogonality of its tensor powers then bounds the missing set by 2^k.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {k m : ℕ}

def sign (a b : Fin 4) : ℤ := if a = b then 1 else -1

def kernel (x y : Fin k → Fin 4) : ℤ := ∏ i, sign (x i) (y i)

private lemma four : ∀ a b : Fin 4,
    (∑ z, sign a z * sign b z) = if a = b then 4 else 0 := by
  decide +kernel

lemma orthogonal (x y : Fin k → Fin 4) :
    (∑ z, kernel x z * kernel y z) = if x = y then (4 : ℤ)^k else 0 := by
  unfold kernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 4)
    (fun i z => sign (x i) z * sign (y i) z)]
  simp_rw [four]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma energy (S : Finset (Fin k → Fin 4)) :
    (∑ z, (∑ x ∈ S, kernel x z)^2) = (S.card : ℤ) * 4^k := by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x ∈ S, (4 : ℤ)^k := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp_rw [orthogonal]
      simp [hx]
    _ = _ := by simp

lemma even_bound (S : Finset (Fin k → Fin 4))
    (he : ∀ x ∈ S, ∀ y ∈ S, kernel x y = 1) : S.card ≤ 2^k := by
  have h : (S.card : ℤ) * (S.card : ℤ)^2 ≤ (S.card : ℤ) * 4^k := by
    rw [← energy S]
    have hc : (S.card : ℤ) * (S.card : ℤ)^2 =
        ∑ z ∈ S, (∑ x ∈ S, kernel x z)^2 := by
      calc
        _ = ∑ _z ∈ S, (S.card : ℤ)^2 := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [Finset.sum_congr (s₂ := S) (g := fun _ => (1 : ℤ)) rfl
            (fun x hx => he x hx z hz)]
          simp
    rw [hc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _)
  by_contra! hgt
  have hgt' : (2 : ℤ)^k < S.card := by exact_mod_cast hgt
  have heq : (4 : ℤ)^k = ((2 : ℤ)^k)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [heq] at h
  have hp : 0 < (2 : ℤ)^k := by positivity
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (by nlinarith) (hp.trans hgt'))

variable {Q : Type} {R : Q → Row m 3 → Prop} {C : Q → Col m 3 → Prop}
    {v : Q → Word m 3}

lemma missing_even (c : Centers R C v) (p : Partition (layer m 3) Q R C)
    {x y : Word m 3} (hx : x ∉ Set.range v) (hy : y ∉ Set.range v) :
    kernel x y = 1 := by
  obtain ⟨e,ex,ey⟩ := same_column (by decide) x y
  let mix (s : Finset (Fin (m+1))) (i : Fin (m+1)) := if i ∈ s then y i else x i
  have hm (s) : incident (mix s) e := by
    intro i
    by_cases hi : i ∈ s
    · simpa [mix,hi] using ey i
    · simpa [mix,hi] using ex i
  have alt (s : Finset (Fin (m+1))) :
      (∏ i ∈ s, sign (x i) (y i)) = if selected C v e (mix s) then -1 else 1 := by
    induction s using Finset.induction_on with
    | empty =>
      have hn : ¬selected C v e x := fun ⟨q,_,he⟩ => hx ⟨q,he⟩
      have me : mix ∅ = x := by funext i; simp [mix]
      simp [me,hn]
    | @insert i s hi ih =>
      have hl : line (mix s) (mix (insert i s)) i := by
        intro j hj
        simp [mix,hj]
      rw [Finset.prod_insert hi,ih]
      by_cases h : x i = y i
      · have eq : mix s = mix (insert i s) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [mix,h]
          · exact hl j hj
        rw [eq]
        simp [sign,h]
      · have hn : mix s i ≠ mix (insert i s) i := by simpa [mix,hi] using h
        have hf := c.flip p hl hn (hm _) (hm _)
        by_cases hu : selected C v e (mix (insert i s))
        · simp [sign,h,hf,hu]
        · simp [sign,h,hf,hu]
  have hn : ¬selected C v e y := fun ⟨q,_,he⟩ => hy ⟨q,he⟩
  have me : mix Finset.univ = y := by funext i; simp [mix]
  simpa only [kernel,me,ite_eq_right hn] using alt Finset.univ

theorem centered_lower [Fintype Q] (c : Centers R C v)
    (p : Partition (layer m 3) Q R C) : 4^(m+1) ≤ card Q + 2^(m+1) := by
  let S := Finset.univ.filter (fun x => x ∉ Set.range v)
  have h := even_bound S (fun _ hx _ hy =>
    missing_even c p (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have hs : card {x // x ∉ Set.range v} ≤ 2^(m+1) := by
    rw [card_subtype]
    exact h
  rw [card_subtype_compl (fun x => x ∈ Set.range v),card_fun,card_fin,card_fin] at hs
  change 4^(m+1) - card (Set.range v) ≤ 2^(m+1) at hs
  have hr := card_range_le v
  omega

#print axioms centered_lower
end Watson.Cover
