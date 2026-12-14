import Watson.WatsonPairs
import Mathlib.Data.Fin.VecNotation

/-!
# Watson's conjectured multiplicativity already fails at the fourth power

Watson, *Nonnegative rank vs. binary rank*, arXiv:1603.07779: the
matrix on page 9 and Conjecture 1 on page 10 of the arXiv PDF. The six
columns in order are
12, 13, 14, 23, 24, 34. We keep the full matrix including the last column.
Obuchi (Zenodo 24586599) proved failure from power 33, and Nishida
(arXiv:2612.00585, Theorems 2 and 3) from 27 with equality at 2.

Of the 625 rows, 256 have exactly one wildcard. The shifted parity
construction replaces those by 240 rectangles and leaves the other
369 rows alone. This argument does not decide the cube.
-/
namespace Watson

def table : Fin 5 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false],
    ![true, false, false, true, true, false],
    ![false, true, false, true, false, true],
    ![false, false, true, false, true, true],
    ![true, true, true, true, true, true]]

def watson (i : Fin 5) (j : Fin 6) : Prop := table i j = true

private def complete : Edges (Fin 4) (Fin 6) where
  lo := ![0,0,0,1,1,2]
  hi := ![1,2,3,2,3,3]
  ne := by decide +kernel

private def row : Fin 5 → Option (Fin 4) := ![some 0, some 1, some 2, some 3, none]

private lemma entries (i : Fin 5) (j : Fin 6) : watson i j ↔ complete.inc (row i) j := by
  unfold watson Edges.inc
  revert i j
  decide +kernel

theorem watson_partition : HasBound (power watson 4) 609 := by
  have h : HasBound (power complete.inc 4) 609 := by
    have hb := complete.paired_bound 2
    norm_num [Fintype.card_fin] at hb
    exact hb
  obtain ⟨ι,fi,R,C,hc,ho,hu⟩ := h
  have entry (r : Fin 4 → Fin 5) (e : Fin 4 → Fin 6) :
      power watson 4 r e ↔ power complete.inc 4 (row ∘ r) e :=
    forall_congr' fun i => entries (r i) (e i)
  refine ⟨ι,fi,fun i r => R i (row ∘ r), C,hc,?_,?_⟩
  · exact fun i r e hr he => (entry r e).mpr (ho i _ e hr he)
  · exact fun r e h => hu _ e ((entry r e).mp h)

theorem watson_four : binaryRank (power watson 4) ≤ 609 :=
  rank_le watson_partition

private theorem extend {R C : Type} [Fintype R] (A : R → C → Prop) (k n : ℕ)
    (h : HasBound (power A k) n) :
    HasBound (power A (k+1)) (n * Fintype.card R) := by
  obtain ⟨ι,fi,U,W,hc,ho,hu⟩ := h
  let tail {X : Type} (r : Fin (k+1) → X) (i : Fin k) := r i.succ
  refine ⟨ι × R, inferInstance, fun p r => U p.1 (tail r) ∧ p.2 = r 0,
    fun p e => W p.1 (tail e) ∧ A p.2 (e 0), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ hc
  · rintro ⟨i,x⟩ r e ⟨hr,hx⟩ ⟨he,ha⟩ j
    change x = r 0 at hx
    refine Fin.cases ?_ (fun t => ho i (tail r) (tail e) hr he t) j
    exact hx ▸ (show A x (e 0) from ha)
  · intro r e h
    obtain ⟨i,⟨hr,he⟩,hi⟩ := hu (tail r) (tail e) (fun j => h j.succ)
    refine ⟨(i,r 0), ⟨⟨hr,rfl⟩, he,h 0⟩, ?_⟩
    rintro ⟨j,y⟩ ⟨⟨hj,hy⟩,hj',_⟩
    exact Prod.ext (hi j ⟨hj,hj'⟩) hy

theorem watson_drop (k : ℕ) (hk : 4 ≤ k) :
    binaryRank (power watson k) ≤ 609 * 5 ^ (k - 4) ∧
    binaryRank (power watson k) < 5 ^ k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have h : HasBound (power watson (4+l)) (609 * 5^l) := by
    induction l with
    | zero => simpa using watson_partition
    | succ l ih =>
      rw [pow_succ, ← mul_assoc]
      have he := extend watson (4+l) _ ih
      rw [Fintype.card_fin] at he
      exact he
  rw [Nat.add_sub_cancel_left, pow_add]
  exact ⟨rank_le h, lt_of_le_of_lt (rank_le h)
    (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))⟩

#print axioms watson_partition
#print axioms watson_four
#print axioms watson_drop
end Watson
