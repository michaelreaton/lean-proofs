import Pentagulation.PentagulationSixCoverTips

/-!
# Rooted strips and the exceptional short middle

The two Boolean indices of a strip indicate the endpoints retained on
entering from the two ends. The constructor for adding a triangle records
the change of index, as well as the cut for gluing the isomorphism back.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical
open Finset

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {a : K.ChordArc} {d e : D} {i j : Bool}

structure Triangle (K : Disk V D F) (d e : D) (i : Bool) : Prop where
  marked : Marked K {d,e}
  empty : K.interiorVertices.card = 0
  len : K.boundaryLength = 3
  deg : ∀ x, K.degree x = 2
  shared : tip K d i = tip K e (!i)
  left : ¬ EndAt K e (tip K d (!i))
  right : ¬ EndAt K d (tip K e i)

structure Level (K : Disk V D F) (d e : D) (p q : ℕ) : Prop where
  apart : Apart K d e
  left : ∀ i, valence K d i = p
  right : ∀ i, valence K e i = q

/-- A quadrilateral, or the two-interior piece with zero, one or two
quadrilaterals. Each end of degree two contributes two to the length. -/
def Short (K : Disk V D F) (d e : D) :=
  ∃ p q, Level K d e p q ∧
    ((K.interiorVertices.card = 0 ∧ K.boundaryLength = 4 ∧ p = 2 ∧ q = 2) ∨
     (K.interiorVertices.card = 2 ∧ 2 ≤ p ∧ p ≤ 3 ∧ 2 ≤ q ∧ q ≤ 3 ∧
       K.boundaryLength + 2*p + 2*q = 18))

def Skew (K : Disk V D F) (d : D) (i : Bool) :=
  valence K d i = 3 ∧ valence K d (!i) = 2

structure Long (K : Disk V D F) (d e : D) (i j : Bool) : Prop where
  empty : K.interiorVertices.card = 0
  len : 4 ≤ K.boundaryLength
  apart : Apart K d e
  left : Skew K d i
  right : Skew K e j

inductive Zig : {V D F : Type} → [Fintype V] → [Fintype D] → [Fintype F] →
    [DecidableEq V] → [DecidableEq D] → [DecidableEq F] →
    Disk V D F → D → D → Bool → Bool → Prop where
  | one {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
      [DecidableEq V] [DecidableEq D] [DecidableEq F]
      {K : Disk V D F} {d e : D} {i : Bool} (t : Triangle K d e i) : Zig K d e i (!i)
  | more {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
      [DecidableEq V] [DecidableEq D] [DecidableEq F]
      {K : Disk V D F} {a : K.ChordArc} (c : Cut a) {x : c.S.Darts} {y : c.T.Darts}
      {i j : Bool} (t : Triangle c.L x c.left.dart i)
      (rest : Zig c.R c.right.dart y (!i) j)
      (info : Long K x.val y.val i j) : Zig K x.val y.val i j

def Band (K : Disk V D F) (d e : D) := Short K d e ∨ ∃ i j, Zig K d e i j

theorem Zig.info (z : Zig K d e i j) :
    (Triangle K d e i ∧ j = !i) ∨ Long K d e i j := by
  cases z with
  | one t => exact Or.inl ⟨t,rfl⟩
  | more _ _ _ h => exact Or.inr h

theorem piece_shape (h : Marked K {d,e}) (hne : d ≠ e) (ch : Chordless K)
    (hj : K.interiorVertices.card ≤ 2) :
    (∃ i, Triangle K d e i) ∨
      ∃ p, Level K d e p p ∧ ((K.interiorVertices.card = 0 ∧ K.boundaryLength = 4 ∧ p = 2) ∨
        (K.interiorVertices.card = 2 ∧ K.boundaryLength = 6 ∧ p = 3)) := by
  have ht : ({d,e} : Finset D).card = 2 := card_pair hne
  by_cases h2 : K.interiorVertices.card = 2
  · obtain ⟨hb,he,hg,-⟩ := h.pair ch ht h2
    exact Or.inr ⟨3, ⟨apart_of_four he,
      fun i => hg _ (mem_ends.mpr ⟨d, by simp, tip_end ..⟩),
      fun i => hg _ (mem_ends.mpr ⟨e, by simp, tip_end ..⟩)⟩, Or.inr ⟨h2,hb,rfl⟩⟩
  obtain ⟨h0,hb,he,hg⟩ := h.few ch ht (by omega)
  rcases hb with hb | hb
  · obtain ⟨i, hi, hl, hr⟩ := h.touch hne hb
    exact Or.inl ⟨i,h,h0,hb,hg,hi,hl,hr⟩
  · exact Or.inr ⟨2, ⟨apart_of_four (by rw [he, K.card_boundaryVertices, hb]),
      fun _ => hg _, fun _ => hg _⟩, Or.inl ⟨h0,hb,rfl⟩⟩

namespace Cut

variable {c : Cut a} {x : c.S.Darts} {y : c.T.Darts}

omit [DecidableEq V] [DecidableEq D] in
theorem shared_iff (x : c.S.Darts) (y : c.T.Darts) (b l : Bool)
    (h : tip K x.val b = tip K y.val l) :
    ∃ k, tip c.L x b = tip c.L c.left.dart k ∧
      tip c.R y l = tip c.R c.right.dart (!k) := by
  have he := (c.ends (tip K x.val b)).mp
    ⟨c.left_tip x b ▸ (tip c.L x b).property,
      ((c.right_tip y l).trans h.symm) ▸ (tip c.R y l).property⟩
  obtain ⟨k,hk⟩ := end_iff.mp he
  exact ⟨k, Subtype.ext ((c.left_tip _ _).trans (hk.trans (c.left_seam k).symm)),
    Subtype.ext ((c.right_tip _ _).trans (h.symm.trans (hk.trans (c.right_seam k).symm)))⟩

omit [DecidableEq V] [DecidableEq D] in
theorem apart_right (x : c.S.Darts) (h : Apart c.R c.right.dart y) :
    Apart K x.val y.val := by
  intro b l he
  obtain ⟨k,_,hr⟩ := shared_iff x y b l he
  exact h _ _ hr.symm

omit [DecidableEq V] [DecidableEq D] in
theorem apart_left (h : Apart c.L x c.left.dart) (y : c.T.Darts) :
    Apart K x.val y.val := by
  intro b l he
  obtain ⟨k,hl,_⟩ := shared_iff x y b l he
  exact h _ _ hl

theorem dropped (t : Marked K {x.val,y.val}) (i : Bool)
    (hl : ¬ EndAt c.L x (tip c.L c.left.dart i))
    (hr : ¬ EndAt c.R y (tip c.R c.right.dart (!i))) :
    5 ≤ valence c.L c.left.dart i + valence c.R c.right.dart (!i) := by
  rw [c.join]
  have hn : tip K a.chord i ∉ Cover.ends K {x.val,y.val} := by
    intro h
    obtain ⟨d,hd,hd'⟩ := mem_ends.mp h
    obtain ⟨b,hb⟩ := end_iff.mp hd'
    rw [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hl (end_iff.mpr ⟨b,Subtype.ext ((c.left_seam i).trans (hb.trans (c.left_tip _ _).symm))⟩)
    · exact hr (end_iff.mpr ⟨b,Subtype.ext ((c.right_seam i).trans (hb.trans (c.right_tip _ _).symm))⟩)
  have := t.high hn
  omega

theorem left_gain (t : Triangle c.L x c.left.dart i) :
    valence K x.val i = valence c.R c.right.dart i + 1 := by
  have h := c.join (!i)
  have he := (c.left_tip x i).symm.trans ((congrArg Subtype.val t.shared).trans (c.left_seam _))
  rw [Bool.not_not, show valence c.L c.left.dart (!i) = 2 from t.deg _, ← he] at h
  unfold valence at *
  omega

theorem right_gain (t : Triangle c.R c.right.dart y i) :
    valence K y.val (!i) = valence c.L c.left.dart (!i) + 1 := by
  have h := c.join (!i)
  have he : tip K y.val (!i) = tip K a.chord (!i) := by
    rw [← c.right_tip, ← t.shared, ← c.right_seam (!i), Bool.not_not]
  rw [Bool.not_not, show valence c.R c.right.dart i = 2 from t.deg _, ← he] at h
  unfold valence at *
  omega

end Cut
end Pentagulation.Six.Cover
