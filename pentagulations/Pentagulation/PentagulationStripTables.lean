import Pentagulation.PentagulationStripSew
import Pentagulation.PentagulationStripCertificate

/-!
# Table presentations of the finite strip pieces

The inverse incidence table checks that directed edges occur only once.
The vertex table identifies a dart at each vertex. Every dart must be
reachable from that representative in the given cyclic order and back.
-/

namespace Pentagulation.Strip

open Function

/-- Finite incidence tables. Each inverse edge row packs one dart index per byte. -/
structure Tables (v d : ℕ) where
  tails : Array ℕ
  reverses : Array ℕ
  turns : Array ℕ
  atVertex : Array ℕ
  atEdge : Array ℕ
  neighbors : Array ℕ

namespace Tables

variable {v d : ℕ} [NeZero v] [NeZero d] (A : Tables v d)

def tail (x : Fin d) : Fin v := Fin.ofNat v (A.tails.getD x.val 0)
def rev (x : Fin d) : Fin d := Fin.ofNat d (A.reverses.getD x.val 0)
def turn (x : Fin d) : Fin d := Fin.ofNat d (A.turns.getD x.val 0)
def vertexDart (x : Fin v) : Fin d := Fin.ofNat d (A.atVertex.getD x.val 0)
def edgeDart (x y : Fin v) : Fin d :=
  Fin.ofNat d (((A.atEdge.getD x.val 0) >>> (8 * y.val)) &&& 255)
def mask (i : ℕ) : ℕ := A.neighbors.getD i 0

structure Valid : Prop where
  reversing : ∀ x, A.rev (A.rev x) = x
  loopless : ∀ x, A.tail x ≠ A.tail (A.rev x)
  inverse : ∀ x, A.edgeDart (A.tail x) (A.tail (A.rev x)) = x
  at_vertex : ∀ x, A.tail (A.vertexDart x) = x
  turns_at_vertex : ∀ x, A.tail (A.turn x) = A.tail x
  reaches : ∀ x, ∃ i j : Fin 4,
    (A.turn^[i.val]) (A.vertexDart (A.tail x)) = x ∧
    (A.turn^[j.val]) x = A.vertexDart (A.tail x)

def ribbon (h : A.Valid) : Ribbon (Fin v) (Fin d) where
  tail := A.tail
  rev := A.rev
  rotate := A.turn
  rev_rev := h.reversing
  loopless := h.loopless
  edges := by
    intro x y he
    rw [← h.inverse x, ← h.inverse y]
    exact congrArg (fun p => A.edgeDart p.1 p.2) he
  tails := fun x => ⟨A.vertexDart x, h.at_vertex x⟩
  rotate_tail := h.turns_at_vertex
  orbit := by
    intro x y he
    obtain ⟨_, i, _, hi⟩ := h.reaches x
    obtain ⟨j, _, hj, _⟩ := h.reaches y
    exact ⟨j.val + i.val, by rw [iterate_add_apply, hi, he, hj]⟩

theorem robust (h : A.Valid) (hv : 3 < v)
    (edges : ∀ x y : Fin v, (A.mask x.val).testBit y.val = true →
      A.tail (A.edgeDart x y) = x ∧ A.tail (A.rev (A.edgeDart x y)) = y)
    (rounds : ℕ) (rows : ∀ a : Fin (v + 1), Certificate.row A.mask v rounds a.val = true) :
    Robust (A.ribbon h).graph :=
  Certificate.robust_of_rows _ hv A.mask
    (fun x y he => ⟨A.edgeDart x y, edges x y he⟩) rounds
    (fun a ha => rows ⟨a, Nat.lt_succ_of_le ha⟩)

def faces {F : Type} (h : A.Valid) (word : F → List (Fin d)) (owner : Fin d → F)
    (steps : ∀ f, (word f).IsChain (fun a b => (A.ribbon h).step a = b) ∧
      (word f).getLast?.map (A.ribbon h).step = (word f).head?)
    (simple : ∀ f, ((word f).map A.tail).Nodup)
    (owns : ∀ a f, a ∈ word f ↔ owner a = f) : Faces (A.ribbon h) F where
  word := word
  follows f := ⟨(steps f).1, fun a b ha hb => by
    have he := (steps f).2
    rw [ha, hb, Option.map_some] at he
    exact Option.some.inj he⟩
  simple := simple
  cover a := ⟨owner a, (owns a _).mpr rfl, fun f hf => ((owns a f).mp hf).symm⟩

def socket (h : A.Valid) (vtx : Fin v) (dart : Fin 3 → Fin d)
    (inj : Injective dart) (port : ∀ i, A.tail (dart i) = vtx)
    (complete : ∀ x, A.tail x = vtx → ∃ i, dart i = x) : Socket (A.ribbon h) where
  vertex := vtx
  port := ⟨dart, inj⟩
  port_tail := port
  complete := complete

end Tables

end Pentagulation.Strip
