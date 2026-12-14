import Pentagulation.PentagulationSixCoverLine

/-!
# Additivity of bounded-face surplus and the end arithmetic
-/

namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {P : Finset D} {d e : D} {i j : Bool}

namespace Cut

omit [DecidableEq V] in
theorem darts_card (c : Cut a) :
    Fintype.card c.S.Darts + Fintype.card c.T.Darts = Fintype.card D + 2 := by
  let A := univ.filter c.S.keeps
  let B := univ.filter c.T.keeps
  have hu : A ∪ B = univ := by ext x; simpa [A,B] using c.darts x
  have hi : A ∩ B = {a.chord,K.reverse a.chord} := by ext x; simpa [A,B] using c.common x
  have hn : a.chord ≠ K.reverse a.chord := fun h => K.endpoints_ne _ (congrArg _ h)
  change Fintype.card (Subtype c.S.keeps) + Fintype.card (Subtype c.T.keeps) = _
  rw [Fintype.card_subtype,Fintype.card_subtype]
  change A.card + B.card = _
  rw [← card_union_add_card_inter,hu,hi,card_univ,card_pair hn]

omit [DecidableEq D] in
theorem balance (t : Marked K P) :
    Fintype.card D + 6 + 2*K.surplus =
      6*K.interiorVertices.card + 4*K.boundaryLength := by
  have he := K.euler
  have hv := K.card_interior_add_boundary
  have hs := K.sum_size_add_boundary
  rw [K.sum_size_eq t.reg.2] at hs
  omega

theorem surplus (c : Cut a) (h : Marked K P) : c.L.surplus + c.R.surplus = K.surplus := by
  have := balance h
  have := balance (c.marked_left h)
  have := balance (c.marked_right h)
  have := c.darts_card
  have := c.lengths.1
  have := c.interiors
  omega

end Cut

theorem Triangle.surplus (t : Triangle K d e i) : K.surplus = 0 := by
  have he := K.euler_interior_add_four_mul_boundary t.marked.reg
  rw [sum_const_nat (m := 2) (fun x _ => t.deg x), K.card_boundaryVertices,
    t.empty,t.len] at he
  omega

theorem Zig.surplus (z : Zig K d e i j) (h : Marked K P) : K.surplus = 0 := by
  induction z with
  | one t => exact t.surplus
  | more c t _ _ ih =>
    rw [← c.surplus h, t.surplus, ih (c.marked_right h)]

/-- The extra numeric information used to exclude a short middle. -/
structure LeafSize (b j : ℕ) : Prop where
  lo : 6 ≤ j
  hi : j ≤ 8
  six : j = 6 → b ≤ 7
  seven : j = 7 → b ≤ 9
  eight : j = 8 → b ≤ 12

theorem LeafSize.sum {b j B J : ℕ} (l : LeafSize b j) (r : LeafSize B J)
    (h : j + J ≤ 14) : b+B ≤ 19 := by
  rcases l with ⟨_,_,_,_,_⟩
  rcases r with ⟨_,_,_,_,_⟩
  omega

structure Leaf (K : Disk V D F) (d : D) : Prop where
  marked : Marked K {d}
  ch : Chordless K
  small : K.interiorVertices.card ≤ 8

theorem Leaf.size (l : Leaf K d) : LeafSize K.boundaryLength K.interiorVertices.card := by
  obtain ⟨h₆,h₇,h₈⟩ := l.marked.leaf_sizes l.ch l.small
  exact ⟨l.marked.small_leaf (by simp) l.ch,l.small,fun h => (h₆ h).1,
    fun h => (h₇ h).1,fun h => (h₈ h).1⟩

theorem Leaf.better (l : Leaf K d) (h : ∀ i, 3 ≤ valence K d i) :
    (K.interiorVertices.card = 6 → K.boundaryLength ≤ 6) ∧
    (K.interiorVertices.card = 8 → K.boundaryLength ≤ 11) := by
  obtain ⟨h₆,_,h₈⟩ := l.marked.leaf_sizes l.ch l.small
  have hp : 3 ≤ K.degree (K.tail d) := h false
  have hq : 3 ≤ K.degree (K.tail (K.reverse d)) := h true
  exact ⟨fun e => (h₆ e).2 (by omega),fun e => (h₈ e).2 (by omega)⟩

theorem Leaf.with_level (l : Leaf K d) (p : ℕ)
    (h : ∀ i, 5 ≤ valence K d i + p) :
    (p = 2 → (K.interiorVertices.card = 6 → K.boundaryLength ≤ 6) ∧
       (K.interiorVertices.card = 8 → K.boundaryLength ≤ 11)) ∧
    (2 ≤ p → K.interiorVertices.card = 6 → K.boundaryLength ≤ p+4) := by
  have h₂ : p = 2 → ∀ i, 3 ≤ valence K d i := fun he i => by have := h i; omega
  exact ⟨fun he => l.better (h₂ he), fun hp hj => by
    by_cases h' : p = 2
    · have := (l.better (h₂ h')).1 hj; omega
    · have := l.size.six hj; omega⟩

/-- The four rows. The first degree is the endpoint dropped first. -/
def Rows (j D p q h : ℕ) : Prop :=
  (j = 6 ∧ D = 1 ∧ p = 3 ∧ q = 3 ∧ h = 0) ∨
  (j = 6 ∧ D = 1 ∧ p = 4 ∧ q = 2 ∧ h = 0) ∨
  (j = 6 ∧ D = 1 ∧ p = 3 ∧ q = 2 ∧ h = 1) ∨
  (j = 7 ∧ D = 2 ∧ p = 3 ∧ q = 2 ∧ h = 0)

theorem four_rows {j D p q h J E r s k : ℕ} (hj : 6 ≤ j) (hp : 3 ≤ p) (hq : 2 ≤ q)
    (he : j+2 = 2*D+p+q+h) (hJ : 6 ≤ J) (hr : 3 ≤ r) (hs : 2 ≤ s)
    (he' : J+2 = 2*E+r+s+k) (total : j+J = 10+D+E) :
    Rows j D p q h ∧ Rows J E r s k := by
  have h₁ : D + 5 ≤ j := by omega
  have h₂ : E + 5 ≤ J := by omega
  unfold Rows
  constructor <;> omega

end Pentagulation.Six.Cover
