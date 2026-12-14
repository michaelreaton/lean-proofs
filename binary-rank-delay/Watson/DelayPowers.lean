import Watson.WatsonLayer
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Regrouping tensor powers of binary matrices

The rectangle counts are unchanged by regrouping coordinates. An
inequality at one exponent propagates to every higher exponent, including
for matrices whose binary rank is not their number of rows.
-/

namespace Watson.Delay
open Fintype
variable {R C S D : Type} [Fintype R]

lemma pull {A : R → C → Prop} {B : S → D → Prop}
    (f : S → R) (g : D → C) (he : ∀ s d, B s d ↔ A (f s) (g d)) :
    binaryRank B ≤ binaryRank A := by
  obtain ⟨ι,fi,U,W,hc,ho,hu⟩ := rank_attained A
  exact rank_le ⟨ι,fi,fun q s => U q (f s),fun q d => W q (g d),hc,
    fun q s d hs hd => (he s d).mpr (ho q _ _ hs hd),
    fun s d h => hu _ _ ((he s d).mp h)⟩

variable (A : R → C → Prop)

theorem one : binaryRank (power A 1) = binaryRank A := by
  apply le_antisymm
  · apply pull (fun r => r 0) (fun c => c 0)
    exact fun _ _ => ⟨fun h => h 0,fun h i => by rwa [Subsingleton.elim i 0]⟩
  · exact pull (fun r _ => r) (fun c _ => c) (fun _ _ => ⟨fun h _ => h,fun h => h 0⟩)

theorem regroup (a b : ℕ) :
    binaryRank (power (power A b) a) = binaryRank (power A (a*b)) := by
  let e : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
  apply le_antisymm
  · apply pull (fun r i => r (e.symm i).1 (e.symm i).2)
      (fun c i => c (e.symm i).1 (e.symm i).2)
    intro r c
    exact ⟨fun h i => h _ _,fun h i j => by simpa using h (e (i,j))⟩
  · apply pull (fun r i j => r (e (i,j))) (fun c i j => c (e (i,j)))
    intro r c
    constructor
    · exact fun h i j => h _
    · intro h i
      obtain ⟨⟨j,l⟩,rfl⟩ := e.surjective i
      exact h j l

theorem split (a b : ℕ) : binaryRank (power A (a+b)) ≤
    binaryRank (power A a) * binaryRank (power A b) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let L {X : Type} (x : Fin (a+b) → X) (i : Fin a) := x (e (.inl i))
  let T {X : Type} (x : Fin (a+b) → X) (i : Fin b) := x (e (.inr i))
  obtain ⟨ι,fi,U,W,hc,ho,hu⟩ := rank_attained (power A a)
  obtain ⟨κ,fk,V,Y,hd,hp,hv⟩ := rank_attained (power A b)
  refine rank_le ⟨ι × κ,inferInstance,fun q r => U q.1 (L r) ∧ V q.2 (T r),
    fun q c => W q.1 (L c) ∧ Y q.2 (T c),?_,?_,?_⟩
  · rw [card_prod]
    exact Nat.mul_le_mul hc hd
  · rintro ⟨i,j⟩ r c ⟨h1,h2⟩ ⟨h3,h4⟩ l
    obtain ⟨z,rfl⟩ := e.surjective l
    cases z with
    | inl x => exact ho i (L r) (L c) h1 h3 x
    | inr x => exact hp j (T r) (T c) h2 h4 x
  · intro r c h
    obtain ⟨i,⟨h1,h2⟩,hi⟩ := hu (L r) (L c) (fun l => h _)
    obtain ⟨j,⟨h3,h4⟩,hj⟩ := hv (T r) (T c) (fun l => h _)
    exact ⟨(i,j),⟨⟨h1,h3⟩,h2,h4⟩,fun q hq =>
      Prod.ext (hi _ ⟨hq.1.1,hq.2.1⟩) (hj _ ⟨hq.1.2,hq.2.2⟩)⟩

theorem upper (k : ℕ) : binaryRank (power A k) ≤ binaryRank A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact rank_le ⟨Unit,inferInstance,fun _ _ => True,fun _ _ => True,by simp,
      fun _ _ _ _ _ i => Fin.elim0 i,fun _ _ _ => ⟨(),⟨trivial,trivial⟩,fun _ _ => rfl⟩⟩
  | succ k ih =>
    have h := split A k 1
    rw [one] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ ih)

theorem persist {m k : ℕ} (h : binaryRank (power A m) < binaryRank A ^ m) (hk : m ≤ k)
    (hA : 0 < binaryRank A) : binaryRank (power A k) < binaryRank A ^ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  exact lt_of_le_of_lt (split A m j) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (upper A j))
    (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hA)))

end Watson.Delay
