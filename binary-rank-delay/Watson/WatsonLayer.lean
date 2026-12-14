import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A partition of one layer of a Kronecker power

For an incidence matrix with one extra all-ones row, we keep singleton
rectangles outside the layer with exactly one occurrence of that row.
On this layer the one-erasure parity check of Obuchi (Zenodo 24586599,
Theorem 1 and Lemma 2) can be shifted **separately for each column tuple**.
This allows a whole family of rectangles to be discarded simultaneously.

The rows of Watson's matrix are vertices plus a wildcard. Each column
specifies two distinct endpoints. Repeated edges are allowed.
-/
namespace Watson

variable {R C V : Type} {k : ℕ}

/-- A binary matrix is represented by its support. Each entry of the
support belongs to exactly one rectangle, and no zero belongs to any. -/
def Partition (A : R → C → Prop) (ι : Type)
    (rows : ι → R → Prop) (cols : ι → C → Prop) : Prop :=
  (∀ i r c, rows i r → cols i c → A r c) ∧
  (∀ r c, A r c → ∃! i, rows i r ∧ cols i c)

def HasBound (A : R → C → Prop) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (rows : ι → R → Prop) (cols : ι → C → Prop),
    Fintype.card ι ≤ n ∧ Partition A ι rows cols

noncomputable def binaryRank (A : R → C → Prop) : ℕ :=
  sInf {n | HasBound A n}

def power (A : R → C → Prop) (k : ℕ) (r : Fin k → R) (c : Fin k → C) : Prop :=
  ∀ i, A (r i) (c i)

theorem rank_le {A : R → C → Prop} {n : ℕ} (h : HasBound A n) :
    binaryRank A ≤ n :=
  Nat.sInf_le h

theorem rank_attained [Fintype R] (A : R → C → Prop) :
    HasBound A (binaryRank A) := by
  apply Nat.sInf_mem (s := {n | HasBound A n})
  refine ⟨Fintype.card R, R, inferInstance, fun i r => i = r, A, le_rfl, ?_, ?_⟩
  · rintro i r c rfl h
    exact h
  · exact fun r c h => ⟨r, ⟨rfl, h⟩, fun _ hi => hi.1⟩

structure Edges (V C : Type) where
  lo : C → V
  hi : C → V
  ne : ∀ c, lo c ≠ hi c

namespace Edges

variable (G : Edges V C)

def inc (r : Option V) (c : C) : Prop :=
  r = none ∨ r = some (G.lo c) ∨ r = some (G.hi c)

def single (r : Fin k → Option V) : Prop := ∃! i, r i = none

def agrees (r : Fin k → Option V) (v : Fin k → V) : Prop :=
  ∀ i, r i = none ∨ r i = some (v i)

def meets (v : Fin k → V) (e : Fin k → C) : Prop :=
  ∀ i, v i = G.lo (e i) ∨ v i = G.hi (e i)

open Finset

variable [DecidableEq V]

def bit (c : C) (x : V) : ZMod 2 := if x = G.lo c then 0 else 1

def parity (e : Fin k → C) (v : Fin k → V) : ZMod 2 :=
  ∑ i, G.bit (e i) (v i)

lemma step (e : Fin k → C) (u v : Fin k → V) (i : Fin k)
    (h : ∀ j, j ≠ i → u j = v j) (hu : u i = G.lo (e i)) (hv : v i = G.hi (e i)) :
    G.parity e v = G.parity e u + 1 := by
  unfold parity
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => G.bit (e j) (u j)) (mem_univ i)]
  have aux : ∑ j ∈ univ.erase i, G.bit (e j) (u j) =
      ∑ j ∈ univ.erase i, G.bit (e j) (v j) :=
    sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  rw [aux, hu, hv]
  simp [bit, (G.ne (e i)).symm]

private lemma binary (a b : ZMod 2) : (a = b ∧ a + 1 ≠ b) ∨ (a ≠ b ∧ a + 1 = b) := by
  revert a b
  decide +kernel

lemma unique_word (r : Fin k → Option V) (e : Fin k → C)
    (hs : single r) (he : power G.inc k r e) (b : ZMod 2) :
    ∃! v, agrees r v ∧ G.meets v e ∧ G.parity e v = b := by
  obtain ⟨i, hi, honly⟩ := hs
  let fill (x : V) (j : Fin k) := (r j).getD x
  let u := fill (G.lo (e i))
  let v := fill (G.hi (e i))
  have hi' (x : V) : fill x i = x := by simp [fill, hi]
  have off (j : Fin k) (hj : j ≠ i) (x : V) : r j = some (fill x j) := by
    have hn : r j ≠ none := fun h => hj (honly j h)
    cases h : r j with
    | none => exact (hn h).elim
    | some y => simp [fill, h]
  have good (x : V) (hx : x = G.lo (e i) ∨ x = G.hi (e i)) :
      agrees r (fill x) ∧ G.meets (fill x) e := by
    constructor
    · intro j
      by_cases h : j = i
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (off j h x)
    · intro j
      by_cases h : j = i
      · subst j
        rwa [hi']
      · have he' := he j
        simpa [inc, off j h x] using he'
  have eqoff (w : Fin k → V) (hw : agrees r w) (x : V) (j : Fin k) (hj : j ≠ i) :
      w j = fill x j := by
    apply Option.some.inj
    exact ((hw j).resolve_left (fun h => hj (honly j h))).symm.trans (off j hj x)
  have hu := good (G.lo (e i)) (.inl rfl)
  have hv := good (G.hi (e i)) (.inr rfl)
  have hp : G.parity e v = G.parity e u + 1 :=
    G.step e u v i (eqoff u hu.1 _) (hi' _) (hi' _)
  have two (w : Fin k → V) (hw : agrees r w) (hm : G.meets w e) :
      w = u ∨ w = v := by
    rcases hm i with h | h
    · left
      funext j
      exact if hj : j = i then hj.symm ▸ h.trans (hi' _).symm else eqoff w hw _ j hj
    · right
      funext j
      exact if hj : j = i then hj.symm ▸ h.trans (hi' _).symm else eqoff w hw _ j hj
  rcases binary (G.parity e u) b with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨u, ⟨hu.1, hu.2, ha⟩, ?_⟩
    rintro w ⟨hw, hm, heq⟩
    exact (two w hw hm).resolve_right fun h => hb (hp.symm.trans (h ▸ heq))
  · refine ⟨v, ⟨hv.1, hv.2, hp.trans hb⟩, ?_⟩
    rintro w ⟨hw, hm, heq⟩
    exact (two w hw hm).resolve_left fun h => ha (h ▸ heq)

end Edges
end Watson
