import Watson.WatsonCutoff

/-!
# Saturation of the test count

Above the threshold a minimum cover has no spare slots and no spare tests.
In particular every rectangle has a row of each wildcard position.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type} [Fintype Q]
  {R : Q → Row m d → Prop} {C : Q → Col m d → Prop}

structure Tight (R : Q → Row m d → Prop) (C : Q → Col m d → Prop) : Prop where
  hd : 3 ≤ d
  hk : d ≤ m
  size : card Q ≤ d * (d+1)^m
  ones : ∀ q r e, R q r → C q e → layer m d r e
  cover : ∀ r e, layer m d r e → ∃ q, R q r ∧ C q e

namespace Tight
variable (h : Tight R C)
include h

lemma saturated :
    (∀ t, card {s // pays R C t s} = d) ∧
    (∀ s, card {t // pays R C t s} = d^m) := by
  have hd : 2 ≤ d := le_trans (by decide) h.hd
  let Slots := Q × Fin (max d (m+1))
  have h1 := fun t => demand R C h.ones h.cover t
  have h2 := fun s => capacity R C hd h.ones s
  have ht : (∑ _t : Test m d, d) ≤ ∑ t, card {s // pays R C t s} :=
    Finset.sum_le_sum fun t _ => h1 t
  have hs : (∑ s, card {t // pays R C t s}) ≤ ∑ _s : Slots, d^m :=
    Finset.sum_le_sum fun s _ => h2 s
  have endpt : (∑ _s : Slots, d^m) ≤ ∑ _t : Test m d, d := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Slots, Test, Edge,
      card_prod, card_fun, card_fin, max_eq_right (Nat.le_succ_of_le h.hk), mul_pow]
    calc
      _ ≤ d * (d+1)^m * (m+1) * d^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.size)
      _ = _ := by ring
  have he := double_count (pays R C)
  have et := le_antisymm ht (he.le.trans (hs.trans endpt))
  have es := le_antisymm hs (endpt.trans (ht.trans he.le))
  constructor
  · intro t
    exact ((Finset.sum_eq_sum_iff_of_le (fun t _ => h1 t)).mp et t (Finset.mem_univ _)).symm
  · intro s
    exact (Finset.sum_eq_sum_iff_of_le (fun s _ => h2 s)).mp es s (Finset.mem_univ _)

lemma multiple {q : Q} {t : Test m d} (ht : eligible R C t q) :
    ¬dedicated R q t.1 := by
  intro hd
  let f : Fin (max d (m+1)) → {s // pays R C t s} :=
    fun i => ⟨(q,i),ht,Or.inl hd⟩
  have hf : Function.Injective f := fun _ _ he => congrArg (fun z => z.val.2) he
  have hc := card_le_of_injective f hf
  rw [card_fin,h.saturated.1] at hc
  have := h.hk
  omega

def slot (d : ℕ) (q : Q) (i : Fin (m+1)) : Q × Fin (max d (m+1)) :=
  (q, Fin.castLE (le_max_right _ _) i)

lemma fixed {q : Q} {i : Fin (m+1)} {t : Test m d}
    (ht : pays R C t (slot d q i)) : t.1 = i := by
  exact Fin.ext (ht.2.resolve_left (h.multiple ht.1)).symm

lemma occupied (q : Q) (i : Fin (m+1)) :
    ∃ t, pays R C t (slot d q i) := by
  have hpos : 0 < card {t // pays R C t (slot d q i)} := by
    rw [h.saturated.2]
    exact Nat.pow_pos (lt_of_lt_of_le (by decide) h.hd)
  obtain ⟨t⟩ := card_pos_iff.mp hpos
  exact ⟨t.val,t.property⟩

lemma represented (q : Q) (i : Fin (m+1)) : ∃ r, R q r ∧ r.1 = i := by
  obtain ⟨t,ht⟩ := h.occupied q i
  exact ⟨focus t,ht.1.1,h.fixed ht⟩

/-- Every coordinate other than the wildcard admits d different edge values
among tests served by this slot. -/
lemma projections (q : Q) (i : Fin (m+1)) (j : Fin m) :
    d ≤ card (Set.range (fun t : {t // pays R C t (slot d q i)} => t.val.2 j)) := by
  let T := {t // pays R C t (slot d q i)}
  let proj (l : Fin m) (t : T) := t.val.2 l
  have hh (l : Fin m) (x y : Set.range (proj l)) : hits x.val.1 y.val := by
    obtain ⟨t,ht⟩ := x.property
    obtain ⟨u,hu⟩ := y.property
    rw [← ht,← hu]
    obtain ⟨a,ha⟩ := u.property.1.2
    have he := h.ones q (focus t.val) _ t.property.1.1 ha l
    change hits (t.val.2 l).1 (column u.val a (t.val.1.succAbove l)) at he
    rw [position R C t.property u.property,other] at he
    exact he
  have hd : 2 ≤ d := le_trans (by decide) h.hd
  choose f hf using fun l => code hd (fun x : Set.range (proj l) => x.val) (hh l)
  let enc (t : T) (l : Fin m) := f l ⟨proj l t,t,rfl⟩
  have inj : Function.Injective enc := by
    intro t u he
    refine Subtype.ext (Prod.ext (position R C t.property u.property) ?_)
    funext l
    exact hf l ⟨proj l t,t,rfl⟩ ⟨proj l u,u,rfl⟩ (congrFun he l)
  have hs : Function.Surjective enc := by
    apply ((bijective_iff_injective_and_card enc).mpr ⟨inj,?_⟩).2
    rw [card_fun,card_fin,card_fin]
    exact h.saturated.2 _
  have hsur : Function.Surjective (f j) := by
    intro b
    obtain ⟨t,ht⟩ := hs (fun _ => b)
    exact ⟨⟨proj j t,t,rfl⟩,congrFun ht j⟩
  simpa only [card_fin] using card_le_of_surjective (f j) hsur

end Tight
end Watson.Cover
