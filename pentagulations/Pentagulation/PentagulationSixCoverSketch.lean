import Pentagulation.PentagulationSixCoverStrip
import Pentagulation.PentagulationSixCoverNest

/-!
# An unordered pair of three rooted disk types suffices
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk
open scoped Classical

structure Board where
  V : Type
  D : Type
  F : Type
  [fv : Fintype V]
  [fd : Fintype D]
  [ff : Fintype F]
  [dv : DecidableEq V]
  [dd : DecidableEq D]
  [df : DecidableEq F]
  K : Disk V D F

attribute [local instance] Board.fv Board.fd Board.ff Board.dv Board.dd Board.df

def board {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F] (K : Disk V D F) : Board where
  V := V
  D := D
  F := F
  K := K

structure Cap where
  b : Board
  d : b.D
  i : Bool
  profile : Profile b.K d i

namespace Cap

noncomputable def word (c : Cap) := bare (orient c.b.K c.i) (port c.b.K c.d c.i)

noncomputable def color (c : Cap) : Fin 3 :=
  if c.word = c3 then 0 else if c.word = c4 then 1 else 2

theorem decode {a b : Cap} (h : a.color = b.color) : a.word = b.word := by
  have ha : a.word = c3 ∨ a.word = c4 ∨ a.word = c5 := a.profile.classify
  have hb : b.word = c3 ∨ b.word = c4 ∨ b.word = c5 := b.profile.classify
  unfold color at h
  split_ifs at h <;> first | contradiction | omega | grind

theorem weight (c : Cap) :
    c.word.rim.length + c.word.inside = c.b.K.boundaryLength + c.b.K.interiorVertices.card := by
  have h := c.profile.leaf.marked.orient c.i
  have t : Reads (orient c.b.K c.i) (port c.b.K c.d c.i) c.word :=
    ⟨h.reg,h.prop,h.rim _ (by simp),rfl⟩
  rw [← t.card,add_comm c.b.K.boundaryLength,c.b.K.card_interior_add_boundary]

end Cap

structure Sketch {D : Type} (A : Frame D) (n : ℕ) where
  a : Cap
  b : Cap
  m : Board
  x : m.D
  y : m.D
  zig : Zig m.K x y a.i b.i
  back : Zig m.K y x b.i a.i
  len : a.word.rim.length + a.word.inside + (b.word.rim.length + b.word.inside) +
    m.K.boundaryLength = n + 18
  attach : ∀ r, Nonempty (Arms (twist A r) (twist (frame a.b.K) r) (twist (frame b.b.K) r)
    (twist (frame m.K) r) a.d b.d x y)

def pairCode (i j : Fin 3) : Fin 6 :=
  if i = 0 then if j = 0 then 0 else if j = 1 then 1 else 2
  else if i = 1 then if j = 0 then 1 else if j = 1 then 3 else 4
  else if j = 0 then 2 else if j = 1 then 4 else 5

theorem pairCode_spec : ∀ i j k l, pairCode i j = pairCode k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide

namespace Sketch

variable {D E : Type} {A : Frame D} {B : Frame E} {n : ℕ}

def swap (s : Sketch A n) : Sketch A n where
  a := s.b
  b := s.a
  m := s.m
  x := s.y
  y := s.x
  zig := s.back
  back := s.zig
  len := by rw [add_comm (s.b.word.rim.length + s.b.word.inside)]; exact s.len
  attach r := (s.attach r).map Arms.swap

noncomputable def code (s : Sketch A n) := pairCode s.a.color s.b.color

theorem ordered (s : Sketch A n) (t : Sketch B n)
    (ha : s.a.color = t.a.color) (hb : s.b.color = t.b.color) :
    ∃ r, Nonempty (Iso A (twist B r)) := by
  have u := Cap.decode ha
  have v := Cap.decode hb
  have len := s.len
  rw [u,v] at len
  have he : s.m.K.boundaryLength = t.m.K.boundaryLength := by have := t.len; omega
  obtain ⟨r,hr⟩ : ∃ r, t.a.i = adjust r s.a.i := by
    by_cases h : t.a.i = s.a.i
    · exact ⟨false,h⟩
    · exact ⟨true,(show ∀ a b : Bool, a ≠ b → a = adjust true b by decide) _ _ h⟩
  obtain ⟨hq,f,hx,hy⟩ := s.zig.iso t.zig he hr
  obtain ⟨l,hl⟩ := s.a.profile.match_at t.a.profile u hr
  obtain ⟨g,hg⟩ := s.b.profile.match_at t.b.profile v hq
  obtain ⟨S⟩ := s.attach false
  obtain ⟨T⟩ := t.attach r
  exact ⟨r,S.iso T l g f hl hg hx hy⟩

theorem iso (s : Sketch A n) (t : Sketch B n) (h : s.code = t.code) :
    ∃ r, Nonempty (Iso A (twist B r)) := by
  rcases pairCode_spec _ _ _ _ h with ⟨u,v⟩ | ⟨u,v⟩
  · exact s.ordered t u v
  · exact s.ordered t.swap u v

end Sketch
end Pentagulation.Six.Cover
