import Watson.DelayEdge

/-!
# Assigning rectangles to low-degree rows

An incidence means that the row belongs to the rectangle and the
rectangle has at least one column. The degree counts such incidences.
Each row of degree below t gets a rectangle containing only its erasures.
We call these rows owners. A clean owner meets only assigned rectangles.
At a given row, clean owners of incident rectangles have distinct shapes.
-/

namespace Watson.Delay
open Finset
open scoped Classical
variable {V Q : Type} [Fintype V] [Fintype Q] {k t : ℕ}
variable (R : Q → Row V k → Prop) (C : Q → Col V k → Prop)

def meets (r : Row V k) (q : Q) : Prop := R q r ∧ ∃ c, C q c

noncomputable def near (r : Row V k) := univ.filter (meets R C r)

omit [Fintype V] in
@[simp] lemma near_iff {r : Row V k} {q : Q} :
    q ∈ near R C r ↔ meets R C r q := mem_filter.trans (and_iff_right (mem_univ _))

def low (t : ℕ) (r : Row V k) := (near R C r).card < t

structure Owners (t : ℕ) where
  pick : Row V k → Q
  incident : ∀ r, low R C t r → meets R C r (pick r)
  erased : ∀ r, low R C t r → ∀ s, R (pick r) s → sub s r

theorem assign (hp : Partition entry Q R C) (hn : 2*t + 2 ≤ Fintype.card V) :
    Nonempty (Owners R C t) := by
  have aux (r : Row V k) : ∃ q, low R C t r →
      meets R C r q ∧ ∀ s, R q s → sub s r := by
    by_cases hl : low R C t r
    · have witness (q : Q) : ∃ s, (∃ u, R q u ∧ ¬sub u r) → R q s ∧ ¬sub s r := by
        by_cases h : ∃ u, R q u ∧ ¬sub u r
        · exact ⟨h.choose,fun _ => h.choose_spec⟩
        · exact ⟨r,fun a => (h a).elim⟩
      choose f hf using witness
      have hs : ((near R C r).image f).card + 2 ≤ Fintype.card V := by
        have h := card_image_le (s := near R C r) (f := f)
        unfold low at hl
        omega
      obtain ⟨c,hr,hc⟩ := solo r _ hs
      obtain ⟨q,⟨hq,he⟩,_⟩ := hp.2 r c hr
      have hm : meets R C r q := ⟨hq,c,he⟩
      refine ⟨q,fun _ => ⟨hm,?_⟩⟩
      intro s h
      by_contra contra
      obtain ⟨ha,hb⟩ := hf q ⟨s,h,contra⟩
      exact hb (hc (f q) (mem_image_of_mem f (near_iff R C |>.mpr hm)) (hp.1 q _ c ha he))
    · obtain ⟨c,hr,_⟩ := solo r ∅ (by simp; omega)
      obtain ⟨q,_⟩ := (hp.2 r c hr).exists
      exact ⟨q,fun h => (hl h).elim⟩
  choose p h using aux
  exact ⟨p,fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩

variable {R C}
namespace Owners
variable (P : Owners R C t)

def assigned (q : Q) := ∃ r, low R C t r ∧ P.pick r = q

def clean (r : Row V k) := low R C t r ∧ ∀ q, meets R C r q → P.assigned q

omit [Fintype V] in
lemma inj {r s} (hr : low R C t r) (hs : low R C t s) (h : P.pick r = P.pick s) :
    r = s := by
  apply antisymm
  · apply P.erased s hs
    rw [← h]
    exact (P.incident r hr).1
  · apply P.erased r hr
    rw [h]
    exact (P.incident s hs).1

noncomputable def owner (q : Q) : Row V k :=
  if h : P.assigned q then h.choose else fun _ => none

omit [Fintype V] in
lemma spec {q} (h : P.assigned q) : low R C t (P.owner q) ∧ P.pick (P.owner q) = q := by
  rw [owner, dite_eq_left h]
  exact h.choose_spec

omit [Fintype V] in
lemma forced (hp : Partition entry Q R C) (r : Row V k) (hr : P.clean r)
    (c : Col V k) (hc : entry r c)
    (avoid : ∀ a ∈ (near R C r).image P.owner, entry a c → sub r a → a = r) :
    C (P.pick r) c := by
  obtain ⟨q,⟨hq,he⟩,_⟩ := hp.2 r c hc
  have hm : meets R C r q := ⟨hq,c,he⟩
  obtain ⟨hl,hp'⟩ := P.spec (hr.2 q hm)
  have hsub := P.erased _ hl r (hp'.symm ▸ hq)
  have ha := hp.1 (P.pick (P.owner q)) _ c (P.incident _ hl).1 (hp'.symm ▸ he)
  have ho := avoid (P.owner q) (mem_image_of_mem _ ((near_iff R C).mpr hm)) ha hsub
  rwa [← ho,hp']

lemma distinct (hp : Partition entry Q R C) (hn : 2*t + 2 ≤ Fintype.card V)
    {u r s} (hr : P.clean r) (hs : P.clean s)
    (hu : R (P.pick r) u) (hv : R (P.pick s) u) (eq : shape r = shape s) : r = s := by
  let A := (near R C r).image P.owner
  let B := (near R C s).image P.owner
  have ha : A.card < t := lt_of_le_of_lt card_image_le hr.1
  have hb : B.card < t := lt_of_le_of_lt card_image_le hs.1
  have hc : (A ∪ B).card + 2 ≤ Fintype.card V := by
    have := card_union_le A B
    omega
  obtain ⟨c,h1,h2,h3⟩ := dual r s eq _ hc
  have h4 := P.forced hp r hr c h1 fun a ha' h => (h3 a (mem_union_left _ ha') h).1
  have h5 := P.forced hp s hs c h2 fun a hb' h => (h3 a (mem_union_right _ hb') h).2
  exact P.inj hr.1 hs.1 ((hp.2 u c (hp.1 _ _ _ hu h4)).unique ⟨hu,h4⟩ ⟨hv,h5⟩)

end Owners
end Watson.Delay
