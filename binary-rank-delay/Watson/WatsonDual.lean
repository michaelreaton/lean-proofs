import Watson.WatsonSeparation

/-!
# Recovering line sums over the field of three elements

For each vertex x choose a triangle containing x. Give its two edges at x
weight -1 and the opposite edge weight +1. Summing against an incidence
row recovers the coordinate at x since -2 = 1 modulo 3. The all-ones row
instead returns -1. Tensoring gives a test for each full word.
-/
namespace Watson.Cover
open Fintype Finset
open scoped Classical
variable {m d : ℕ} {Q : Type}

private lemma edge_of_ne {x y : Fin (d+1)} (h : x ≠ y) :
    ∃ a : Edge d, ∀ z, hits z a ↔ z = x ∨ z = y := by
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq h.symm
  exact ⟨(x,b),fun z => by simp [hits,hb]⟩

private lemma triangle (hd : 2 ≤ d) (x : Fin (d+1)) :
    ∃ (e : Fin 3 → Edge d) (w : Fin 3 → ZMod 3), (∑ i, w i) = -1 ∧
      ∀ z, (∑ i, if hits z (e i) then w i else 0) = if z = x then 1 else 0 := by
  let y := x.succAbove ⟨0,by omega⟩
  let t := x.succAbove ⟨1,by omega⟩
  have hxy : x ≠ y := (x.succAbove_ne _).symm
  have hxt : x ≠ t := (x.succAbove_ne _).symm
  have hyt : y ≠ t := fun he => by
    have hh := Fin.succAbove_right_injective he
    have := congrArg Fin.val hh
    simp at this
  obtain ⟨a,ha⟩ := edge_of_ne hxy
  obtain ⟨b,hb⟩ := edge_of_ne hxt
  obtain ⟨c,hc⟩ := edge_of_ne hyt
  let e : Fin 3 → Edge d := fun i => if i = 0 then a else if i = 1 then b else c
  let w : Fin 3 → ZMod 3 := fun i => if i = 2 then 1 else -1
  refine ⟨e,w,by decide +kernel,?_⟩
  intro z
  have hh : (-1 : ZMod 3) + -1 = 1 := by decide +kernel
  by_cases hzx : z = x
  · subst z
    simp [Fin.sum_univ_succ,e,w,ha,hb,hc,hxy,hxt,hh]
  by_cases hzy : z = y
  · subst z
    simp [Fin.sum_univ_succ,e,w,ha,hb,hc,hzx,hyt]
  by_cases hzt : z = t
  · subst z
    simp [Fin.sum_univ_succ,e,w,ha,hb,hc,hzx,hzy]
  simp [Fin.sum_univ_succ,e,w,ha,hb,hc,hzx,hzy,hzt]

/-- A word test is a signed sum of columns. It evaluates to -1 on the
lines through the word and to zero on every other row. -/
lemma word_test (hd : 2 ≤ d) (x : Word m d) :
    ∃ (e : (Fin (m+1) → Fin 3) → Col m d) (w : (Fin (m+1) → Fin 3) → ZMod 3),
      ∀ r, (∑ a, if layer m d r (e a) then w a else 0) =
        if extendsRow r x then -1 else 0 := by
  choose E W hw ht using fun i => triangle hd (x i)
  let e (a : Fin (m+1) → Fin 3) : Col m d := fun i => E i (a i)
  let w (a : Fin (m+1) → Fin 3) : ZMod 3 := ∏ i, W i (a i)
  refine ⟨e,w,?_⟩
  intro r
  let f : Fin (m+1) → Fin 3 → ZMod 3 := Fin.insertNth
    (α := fun _ => Fin 3 → ZMod 3) r.1 (W r.1)
    (fun j b => if hits (r.2 j) (E (r.1.succAbove j) b) then W (r.1.succAbove j) b else 0)
  have he (a : Fin (m+1) → Fin 3) :
      (if layer m d r (e a) then w a else 0) = ∏ i, f i (a i) := by
    rw [Fin.prod_univ_succAbove _ r.1]
    simp only [f,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    by_cases h : layer m d r (e a)
    · rw [ite_eq_left h]
      unfold w
      rw [Fin.prod_univ_succAbove _ r.1]
      congr 1
      exact Finset.prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
    · rw [ite_eq_right h]
      unfold layer at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      symm
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [Finset.sum_congr rfl (fun a _ => he a), ← Fintype.prod_sum f,
    Fin.prod_univ_succAbove _ r.1]
  simp only [f,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,hw,ht]
  rw [Finset.prod_boole]
  by_cases hx : extendsRow r x
  · simp [extendsRow, show ∀ j, x (r.1.succAbove j) = r.2 j from hx]
  · have hn : ¬∀ j, x (r.1.succAbove j) = r.2 j := hx
    simp [extendsRow, eq_comm, hn]

lemma dual_factor [Fintype Q] {R : Q → Row m d → Prop} {C : Q → Col m d → Prop}
    (hd : 2 ≤ d) (p : Partition (layer m d) Q R C) :
    ∃ D : Q → Word m d → ZMod 3, ∀ r x,
      (∑ q, if R q r then D q x else 0) = if extendsRow r x then -1 else 0 := by
  choose E W H using word_test (m := m) hd
  refine ⟨fun q x => ∑ a, if C q (E x a) then W x a else 0,?_⟩
  intro r x
  rw [← H x r]
  have expand (q : Q) :
      (if R q r then ∑ a, if C q (E x a) then W x a else 0 else 0) =
      ∑ a, if R q r then (if C q (E x a) then W x a else 0) else 0 := by
    by_cases hr : R q r <;> simp [hr]
  rw [Finset.sum_congr rfl (fun q _ => expand q)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : layer m d r (E x a)
  · obtain ⟨q,⟨hr,hc⟩,hu⟩ := p.2 r _ h
    rw [ite_eq_left h,sum_eq_single_of_mem q (mem_univ _)]
    · simp [hr,hc]
    · intro j _ hj
      by_cases h1 : R j r
      · have h2 : ¬C j (E x a) := fun h2 => hj (hu j ⟨h1,h2⟩)
        simp [h2]
      · simp [h1]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hr : R q r
    · have hc : ¬C q (E x a) := fun hc => h (p.1 q _ _ hr hc)
      simp [hc]
    · simp [hr]

end Watson.Cover
