import Watson.DelayBroad
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Sampling a block on an L by L grid

A broad rectangle based at another block can cover a test cell only
in one of two thin sets. If all remaining cells use one designated
rectangle, it must be broad on both sides. At a block admitting no
principal rectangle, each rectangle covers at most L cells of a
strong grid.
-/

namespace Watson.Delay.Mixed
open Fintype
open scoped Classical
variable {V Q : Type} {k L : ℕ} {R C : Side V Q k}

abbrev Count (D : Side V Q k) (q : Q) (u : Row V k) (T : Fin L → Col V k) :=
  {i // D q (u,T i)}

private lemma grid_aux {X : Type} [Fintype X] (A B : Fin L → Fin L → Prop)
    (P T : X → Fin L → Prop) (n : ℕ)
    (ha : ∀ i, card {j // A i j} ≤ n) (hb : ∀ j, card {i // B j i} ≤ n)
    (cover : ∀ i j, A i j ∨ B j i ∨ ∃ x, P x i ∧ T x j) :
    L*L ≤ L*n + L*n + ∑ x, card {i // P x i} * card {j // T x j} := by
  let I := ((Σ i, {j // A i j}) ⊕ (Σ j, {i // B j i})) ⊕
      (Σ x, {i // P x i} × {j // T x j})
  let f : I → Fin L × Fin L := fun z => match z with
    | .inl (.inl a) => (a.1,a.2.val)
    | .inl (.inr b) => (b.2.val,b.1)
    | .inr c => (c.2.1.val,c.2.2.val)
  have hf : Function.Surjective f := by
    rintro ⟨i,j⟩
    rcases cover i j with h|h|⟨x,h,g⟩
    · exact ⟨.inl (.inl ⟨i,j,h⟩),rfl⟩
    · exact ⟨.inl (.inr ⟨j,i,h⟩),rfl⟩
    · exact ⟨.inr ⟨x,⟨i,h⟩,⟨j,g⟩⟩,rfl⟩
  have h := card_le_of_surjective f hf
  simp only [I,card_prod,card_fin,card_sum,card_sigma] at h
  apply le_trans h
  apply Nat.add_le_add_right
  exact Nat.add_le_add (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i))
    (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))

lemma grid [Fintype V] (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    {u v : Row V k} {E T : Fin L → Col V k} (he : sample v E) (ht : sample u T)
    {X : Type} [Fintype X] (f : X → Q)
    (h : ∀ q, touch R C q (u,v) → (∃ x, f x = q) ∨
      ∃ w, broad R C L q w ∧ w ≠ (u,v)) :
    L*L ≤ L*cap k + L*cap k +
      ∑ x, card (Count R (f x) u E) * card (Count C (f x) v T) := by
  apply grid_aux (fun i j => thin R C L u v (E i) (T j))
    (fun j i => thin C R L v u (T j) (E i))
    (fun x i => R (f x) (u,E i)) (fun x j => C (f x) (v,T j))
    _ (fun i => thin_bound hp hn ht v (E i))
    (fun j => thin_bound (flip hp) hn he u (T j))
  intro i j
  obtain ⟨q,⟨hr,hc⟩,_⟩ := hp.2 (u,E i) (v,T j) ⟨ht.1 j,he.1 i⟩
  rcases h q ⟨⟨_,hr⟩,_,hc⟩ with ⟨x,rfl⟩|⟨⟨r,s⟩,hb,hne⟩
  · exact .inr (.inr ⟨x,hr,hc⟩)
  · by_cases e : r = u
    · exact .inr (.inl ⟨q,s,r,reverse hb,hc,hr,fun g => hne (Prod.ext e g)⟩)
    · exact .inl ⟨q,r,s,hb,hr,hc,e⟩

lemma large [Fintype V] (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    (hl : 4*cap k < L) {z : Block V k} {p : Q} (hm : main R C p z)
    (h : ∀ q, touch R C q z → q = p ∨ ∃ w, broad R C L q w ∧ w ≠ z) :
    broad R C L p z := by
  have aux (E T : Fin L → Col V k) (he : sample z.2 E) (ht : sample z.1 T) :
      L < 2 * card (Count R p z.1 E) ∧ L < 2 * card (Count C p z.2 T) := by
    have h0 := grid hp hn he ht (fun _ : Unit => p) (by
      intro q hq
      rcases h q hq with rfl|h'
      · exact .inl ⟨(),rfl⟩
      · exact .inr h')
    rw [Fintype.sum_unique] at h0
    have h1 : card (Count R p z.1 E) ≤ L := (card_subtype_le _).trans (card_fin _).le
    have h2 : card (Count C p z.2 T) ≤ L := (card_subtype_le _).trans (card_fin _).le
    have key (n : ℕ) (h : L*L ≤ L*cap k + L*cap k + L*n) : L < 2*n := by
      rw [← Nat.mul_add,← Nat.mul_add] at h
      have := Nat.le_of_mul_le_mul_left h (show 0 < L by omega)
      omega
    constructor
    · apply key
      rw [mul_comm L (card _)]
      exact h0.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)
    · exact key _ (h0.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _))
  obtain ⟨E,he⟩ := tests hn z.2
  obtain ⟨T,ht⟩ := tests hn z.1
  exact ⟨hm,fun A ha => (aux E A he.sample ha).2,fun B hb => (aux B T hb ht.sample).1⟩

private lemma sparse (hp : Partition cross Q R C) {u v : Row V k}
    {E T : Fin L → Col V k} (he : strong v E) (ht : strong u T)
    {q : Q} (hn : ¬main R C q (u,v)) :
    card (Count R q u E) * card (Count C q v T) ≤ L := by
  have h1 : card (Count R q u E) ≤ L := (card_subtype_le _).trans (card_fin _).le
  have h2 : card (Count C q v T) ≤ L := (card_subtype_le _).trans (card_fin _).le
  by_cases ha : card (Count R q u E) ≤ 1
  · simpa using Nat.mul_le_mul ha h2
  by_cases hb : card (Count C q v T) ≤ 1
  · simpa using Nat.mul_le_mul h1 hb
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_not_ge ha)
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp (lt_of_not_ge hb)
  refine (hn ⟨⟨⟨_,i.property⟩,_,a.property⟩,?_⟩).elim
  intro w hw
  exact ⟨ht.2 _ _ _ (visible hp i.property a.property hw).1
    (visible hp i.property b.property hw).1 (fun e => hab (Subtype.ext e)),
    he.2 _ _ _ (visible hp i.property a.property hw).2
    (visible hp j.property a.property hw).2 (fun e => hij (Subtype.ext e))⟩

lemma demand [Fintype V] (hp : Partition cross Q R C) (hn : 2*L ≤ card V)
    (hl : 0 < L) {z : Block V k} (hm : ∀ q, ¬main R C q z)
    {X : Type} [Fintype X] (f : X → Q)
    (h : ∀ q, touch R C q z → (∃ x, f x = q) ∨ ∃ w, broad R C L q w ∧ w ≠ z) :
    L ≤ cap k + cap k + card X := by
  obtain ⟨E,he⟩ := tests hn z.2
  obtain ⟨T,ht⟩ := tests hn z.1
  have h0 := grid hp hn he.sample ht.sample f h
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun x _ => sparse hp he ht (hm (f x))
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm (card X)] at h1
  have h2 := h0.trans (Nat.add_le_add_left h1 _)
  rw [← Nat.mul_add,← Nat.mul_add] at h2
  exact Nat.le_of_mul_le_mul_left h2 hl

end Watson.Delay.Mixed
