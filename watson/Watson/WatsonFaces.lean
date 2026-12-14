import Watson.WatsonFourth

/-!
# The two-wildcard layer of Watson's cube

These rows fix one vertex in one of three coordinates. There are 1296
ones. An all-ones rectangle contains at most 108 of them, even allowing
overlap with other rectangles.
-/
namespace Watson.Cube
open Fintype
open scoped Classical

abbrev Face := Fin 3 × Fin 4
abbrev Column := Fin 3 → Fin 6

def face (r : Face) (e : Column) : Prop := watson r.2.castSucc (e r.1)

private def nrow (f : Fin 4 → Bool) : ℕ := ∑ x, if f x then 1 else 0
private def ncol (f : Fin 4 → Bool) : ℕ :=
  ∑ j : Fin 6, if (∀ x, f x = true → table x.castSucc j = true) then 1 else 0

private lemma options (f : Fin 4 → Bool) :
    (nrow f = 0 ∧ ncol f = 6) ∨ (nrow f = 1 ∧ ncol f = 3) ∨
    (nrow f = 2 ∧ ncol f = 1) ∨ ncol f = 0 := by
  have aux : ∀ a b c d : Bool,
      let g := ![a,b,c,d]
      (nrow g = 0 ∧ ncol g = 6) ∨ (nrow g = 1 ∧ ncol g = 3) ∨
      (nrow g = 2 ∧ ncol g = 1) ∨ ncol g = 0 := by decide +kernel
  have hf : f = ![f 0,f 1,f 2,f 3] := by funext i; fin_cases i <;> rfl
  rw [hf]
  exact aux _ _ _ _

private lemma cap (a b c : Fin 4 → Bool) :
    (nrow a + nrow b + nrow c) * (ncol a * ncol b * ncol c) ≤ 108 := by
  rcases options a with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|v <;>
    rcases options b with ⟨w,x⟩|⟨w,x⟩|⟨w,x⟩|x <;>
    rcases options c with ⟨y,z⟩|⟨y,z⟩|⟨y,z⟩|z <;> simp_all

private lemma face_mass (r : Face) :
    (∑ e : Column, if face r e then 1 else 0 : ℕ) = 108 := by
  let f (i : Fin 3) (j : Fin 6) : ℕ :=
    if i = r.1 then (if table r.2.castSucc j then 1 else 0) else 1
  have h (e : Column) : (if face r e then 1 else 0 : ℕ) = ∏ i, f i (e i) := by
    unfold f
    rw [Fintype.prod_ite_eq']
    by_cases h : face r e <;> simp [face,watson] at h ⊢ <;> simp [h]
  rw [Finset.sum_congr rfl (fun e _ => h e),← Fintype.prod_sum f]
  have h3 : ∀ x : Fin 4, (∑ j : Fin 6, if table x.castSucc j then 1 else 0 : ℕ) = 3 := by
    decide +kernel
  have hs (i : Fin 3) : ∑ j, f i j = if i = r.1 then 3 else 6 := by
    by_cases hi : i = r.1 <;> simp [f,hi,h3]
  simp_rw [hs]
  rw [Fin.prod_univ_three]
  generalize r.1 = i
  fin_cases i <;> decide

private lemma rect_mass (R : Face → Prop) (C : Column → Prop)
    (ho : ∀ r e, R r → C e → face r e) :
    (∑ r, ∑ e, if R r ∧ C e then 1 else 0 : ℕ) ≤ 108 := by
  let f (i : Fin 3) (x : Fin 4) := decide (R (i,x))
  have hr : (∑ r, if R r then 1 else 0 : ℕ) = ∑ i, nrow (f i) := by
    rw [Fintype.sum_prod_type]
    simp [nrow,f]
  have hc : (∑ e, if C e then 1 else 0 : ℕ) ≤ ∏ i, ncol (f i) := by
    let g (i : Fin 3) (j : Fin 6) : ℕ :=
      if (∀ x, f i x = true → table x.castSucc j = true) then 1 else 0
    change _ ≤ ∏ i, ∑ j, g i j
    rw [Fintype.prod_sum]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : C e
    · have h1 (i : Fin 3) : g i (e i) = 1 := by
        apply ite_eq_left
        exact fun x hx => ho (i,x) e (of_decide_eq_true hx) he
      simp [he,h1]
    · simp [he]
  calc
    _ = (∑ r, if R r then 1 else 0) * (∑ e, if C e then 1 else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : R r <;> simp [h]
    _ ≤ (∑ i, nrow (f i)) * (∏ i, ncol (f i)) := Nat.mul_le_mul hr.le hc
    _ ≤ 108 := by rw [Fin.sum_univ_three,Fin.prod_univ_three]; exact cap _ _ _

theorem face_lower {Q : Type} [Fintype Q] (R : Q → Face → Prop) (C : Q → Column → Prop)
    (ho : ∀ q r e, R q r → C q e → face r e)
    (hu : ∀ r e, face r e → ∃ q, R q r ∧ C q e) : 12 ≤ card Q := by
  have h : 1296 ≤ card Q * 108 := by
    calc
      1296 = ∑ r, ∑ e, if face r e then 1 else 0 := by simp only [face_mass]; simp [Face]
      _ ≤ ∑ r, ∑ e, ∑ q, if R q r ∧ C q e then 1 else 0 := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro e _
        by_cases he : face r e
        · obtain ⟨q,hr,hc⟩ := hu r e he
          exact (show (if face r e then 1 else 0 : ℕ) ≤ (if R q r ∧ C q e then 1 else 0) by
            simp [hr,hc,he]).trans (Finset.single_le_sum (f := fun w =>
              if R w r ∧ C w e then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
        · simp [he]
      _ = ∑ q, ∑ r, ∑ e, if R q r ∧ C q e then 1 else 0 := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (q : Q) (r : Face) =>
          ∑ e, if R q r ∧ C q e then 1 else 0)]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ ≤ ∑ _q : Q, 108 := Finset.sum_le_sum fun q _ => rect_mass _ _ (ho q)
      _ = _ := by simp
  omega

#print axioms face_lower
end Watson.Cube
