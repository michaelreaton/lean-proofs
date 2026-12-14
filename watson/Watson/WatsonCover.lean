import Watson.WatsonLayer
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum

/-!
# The obstruction on the single-wildcard layer

Write n = d+1 for the number of vertices and k = m+1 for the exponent.
Index the edges of the complete graph by a vertex and the index of a
different vertex. Each edge thus occurs in both orders, duplicating columns.
A test fixes the wildcard position and the ordered edges at the m other
positions. Its row specifies the first endpoint of each of these edges.

For each rectangle provide max d k slots. A rectangle involving several wildcard
positions must use the slot of the test's position. A rectangle dedicated
to a single position can use all slots there. Every test requires at
least d slots, by the vertex cover number of the complete graph.
-/
namespace Watson.Cover
open Fintype
open scoped Classical
variable {m d : ℕ} {Q : Type}

abbrev Edge (d : ℕ) := Fin (d+1) × Fin d
abbrev Row (m d : ℕ) := Fin (m+1) × (Fin m → Fin (d+1))
abbrev Col (m d : ℕ) := Fin (m+1) → Edge d
abbrev Test (m d : ℕ) := Fin (m+1) × (Fin m → Edge d)

def hits (x : Fin (d+1)) (a : Edge d) : Prop :=
  x = a.1 ∨ x = a.1.succAbove a.2

def layer (m d : ℕ) (r : Row m d) (e : Col m d) : Prop :=
  ∀ j, hits (r.2 j) (e (r.1.succAbove j))

def focus (t : Test m d) : Row m d := (t.1, fun j => (t.2 j).1)

def column (t : Test m d) (a : Edge d) : Col m d :=
  Fin.insertNth (α := fun _ => Edge d) t.1 a t.2

@[simp] lemma center (t : Test m d) (a : Edge d) : column t a t.1 = a := by
  simp [column]

@[simp] lemma other (t : Test m d) (a : Edge d) (j : Fin m) :
    column t a (t.1.succAbove j) = t.2 j := by
  simp [column]

lemma positive (t : Test m d) (a : Edge d) : layer m d (focus t) (column t a) := by
  intro j
  simp [focus, hits]

lemma vertex_cover [Fintype Q] (f : Q → Fin (d+1))
    (h : ∀ a : Edge d, ∃ q, hits (f q) a) : d ≤ card Q := by
  by_contra! hsmall
  let S := Finset.univ.image f
  have hs : S.card < d := lt_of_le_of_lt Finset.card_image_le (by simpa using hsmall)
  have hc : 1 < Sᶜ.card := by
    rw [Finset.card_compl, card_fin]
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hc
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hxy.symm
  obtain ⟨q,hq⟩ := h (x,b)
  change f q = x ∨ f q = x.succAbove b at hq
  rw [hb] at hq
  rcases hq with hq | hq
  · exact Finset.mem_compl.mp hx (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩)
  · exact Finset.mem_compl.mp hy (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩)

variable (R : Q → Row m d → Prop) (C : Q → Col m d → Prop)

def dedicated (q : Q) (i : Fin (m+1)) : Prop := ∀ r, R q r → r.1 = i

def eligible (t : Test m d) (q : Q) : Prop :=
  R q (focus t) ∧ ∃ a, C q (column t a)

def pays (t : Test m d) (s : Q × Fin (max d (m+1))) : Prop :=
  eligible R C t s.1 ∧ (dedicated R s.1 t.1 ∨ s.2.val = t.1.val)

/-- For a rectangle using another position too, one fixed vertex
must meet every edge it can cover at the wildcard position. -/
lemma pinned (ho : ∀ q r e, R q r → C q e → layer m d r e)
    (t : Test m d) (q : Q) (h : ¬ dedicated R q t.1) :
    ∃ x, ∀ a, C q (column t a) → hits x a := by
  unfold dedicated at h
  push Not at h
  obtain ⟨r,hr,hne⟩ := h
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne.symm
  refine ⟨r.2 j, fun a ha => ?_⟩
  have hh := ho q r _ hr ha j
  rwa [hj, center] at hh

theorem demand [Fintype Q]
    (ho : ∀ q r e, R q r → C q e → layer m d r e)
    (hu : ∀ r e, layer m d r e → ∃ q, R q r ∧ C q e) (t : Test m d) :
    d ≤ card {s // pays R C t s} := by
  by_cases h : ∃ q, eligible R C t q ∧ dedicated R q t.1
  · obtain ⟨q,hq,hd⟩ := h
    let f : Fin d → {s // pays R C t s} := fun b => ⟨(q,Fin.castLE (le_max_left d (m+1)) b),hq,Or.inl hd⟩
    have hf : Function.Injective f := fun _ _ he =>
      Fin.castLE_injective (le_max_left d (m+1)) (congrArg (fun z => z.val.2) he)
    simpa using card_le_of_injective f hf
  · have pin (q : {q // eligible R C t q}) :
        ∃ x, ∀ a, C q.val (column t a) → hits x a :=
      pinned R C ho t q.val (fun hd => h ⟨q.val,q.property,hd⟩)
    choose v hv using pin
    have hcard : d ≤ card {q // eligible R C t q} := by
      apply vertex_cover v
      intro a
      obtain ⟨q,hr,hc⟩ := hu _ _ (positive t a)
      let z : {q // eligible R C t q} := ⟨q,hr,a,hc⟩
      exact ⟨z,hv z a hc⟩
    let f : {q // eligible R C t q} → {s // pays R C t s} :=
      fun q => ⟨(q.val,Fin.castLE (le_max_right d (m+1)) t.1),q.property,Or.inr rfl⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun z => z.val.1) he)
    exact hcard.trans (card_le_of_injective f hf)

end Watson.Cover
