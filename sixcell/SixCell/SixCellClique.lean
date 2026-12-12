import SixCell.SixCellRoots
import SixCell.SixCellFrame

/-! # Forcing a regular tetrahedron among the shortest edges -/
noncomputable section
namespace SixCell
open Finset

lemma near_mem {x : Cloud} {i j : Idx} {s : Finset Idx} :
    j ∈ near x i s ↔ j ∈ s ∧ ip x i j = gold := by
  classical
  exact mem_filter

lemma near_degree {x : Cloud} (hx : Restricted x) (i : Idx) (s : Finset Idx)
    (hs : ∀ j ∈ s, ip x i j = gold) (r : ℕ) (npos : 0 < s.card)
    (h : 2 * (1 + r * (gold-1)) < s.card * (gold-1)) :
    ∃ j ∈ s, r < (near x j s).card := by
  classical
  by_contra! bad
  let y := ∑ j ∈ s, x j
  have e : 2 * inner ℝ (x i) y = s.card * gold := by
    unfold y
    rw [inner_sum, mul_sum]
    change ∑ j ∈ s, ip x i j = _
    rw [sum_congr rfl (g := fun _ => gold) hs, sum_const, nsmul_eq_mul]
  have u := real_inner_mul_inner_self_le (x i) y
  rw [real_inner_self_eq_norm_sq, hx.1.2, one_pow, one_mul] at u
  have p (j k : Idx) : ip x j k ≤
      1 + (if j = k then (1:ℝ) else 0) + (if ip x j k = gold then gold-1 else 0) := by
    by_cases he : j = k
    · subst k
      simp [ip_self hx.1, ne_of_gt gold_bounds.2]; norm_num
    by_cases eq : ip x j k = gold
    · simp [he, eq]
    simp only [he, eq, ↓reduceIte]
    obtain ⟨gl,gu⟩ := gold_bounds
    rcases roots (hx.2 j k he) with h|h|h|h|h|h|h|h <;> first | contradiction | linarith
  have row (j : Idx) (hj : j ∈ s) :
      ∑ k ∈ s, ip x j k ≤ s.card + 1 + r * (gold-1) := by
    refine (sum_le_sum (fun k (_ : k ∈ s) => p j k)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hj, ← sum_filter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bad j hj)) (by linarith [gold_bounds.1]))
  have m : 2 * inner ℝ y y ≤ s.card * (s.card + 1 + r * (gold-1)) := by
    have v := sum_le_sum row
    simp only [sum_const, nsmul_eq_mul, ip, ← mul_sum, ← inner_sum, ← sum_inner] at v
    exact v
  have a : (s.card : ℝ) > 0 := by exact_mod_cast npos
  have z : (s.card : ℝ)^2 * gold^2 ≤ 4 * inner ℝ y y := by
    rw [← mul_pow, ← e]
    nlinarith
  rw [golden] at z
  linarith [mul_lt_mul_of_pos_left h a]

/-- First take a vertex with at least twelve nearest neighbors. Within
that set some vertex has at least four neighbors. Among those four there
must still be an edge, completing the tetrahedron. -/
theorem has_frame {x : Cloud} (hx : Restricted x) :
    ∃ a : Fin 4 → Idx, Frame (x ∘ a) := by
  obtain ⟨i,hi⟩ := exists_contacts hx
  have hg : 3/2 < gold := by nlinarith [golden, gold_bounds.1]
  let s := near x i univ
  have hs (j) (hj : j ∈ s) : ip x i j = gold := (near_mem.mp hj).2
  obtain ⟨j,hj,dj⟩ := near_degree hx i s hs 3 (by unfold s; omega) (by
    have b : 12 ≤ (s.card : ℝ) := by exact_mod_cast hi
    push_cast
    nlinarith)
  let t := near x j s
  have ht (k) (hk : k ∈ t) : ip x j k = gold := (near_mem.mp hk).2
  obtain ⟨k,hk,dk⟩ := near_degree hx j t ht 0 (by unfold t; omega) (by
    have b : 4 ≤ (t.card : ℝ) := by exact_mod_cast (show 4 ≤ t.card from dj)
    push_cast
    nlinarith)
  obtain ⟨l,hl⟩ := card_pos.mp dk
  obtain ⟨lt',kl⟩ := near_mem.mp hl
  have ij := hs _ hj
  have ik := hs _ (near_mem.mp hk).1
  have il := hs _ (near_mem.mp lt').1
  have jk := ht _ hk
  have jl := ht _ lt'
  have ji := (ip_comm x j i).trans ij
  have ki := (ip_comm x k i).trans ik
  have li := (ip_comm x l i).trans il
  have kj := (ip_comm x k j).trans jk
  have lj := (ip_comm x l j).trans jl
  have lk := (ip_comm x l k).trans kl
  refine ⟨![i,j,k,l], ?_⟩
  intro a b
  change ip x (![i,j,k,l] a) (![i,j,k,l] b) = _
  fin_cases a <;> fin_cases b <;>
    simp [ip_self hx.1, ij, ik, il, jk, jl, kl, ji, ki, li, kj, lj, lk]

end SixCell
