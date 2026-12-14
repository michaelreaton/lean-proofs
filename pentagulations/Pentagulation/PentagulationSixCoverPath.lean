import Pentagulation.PentagulationSixCoverPorts
import Pentagulation.PentagulationSixCoverLift

/-!
# The chord tree is a path

A port is an outer dart along which another part was cut off. We charge
six interiors to each port of the region currently being cut. This
invariant does not require an order of processing the chords. At most two
ports can occur on any region. In the final decomposition there are two
one-port leaves, all other pieces have two ports, and at most two interior
vertices are in those middle pieces combined.
-/
namespace Pentagulation.Six.Cover
open LowerBridge LowerBridge.Disk Hand
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq D] [DecidableEq F]
  {K : Disk V D F} {P : Finset D}

omit [DecidableEq V] [DecidableEq D] in
theorem has_cut (h : ¬ Chordless K) : ∃ a : K.ChordArc, Nonempty (Cut a) := by
  have hex : ∃ d, K.IsChord d := by
    by_contra! hn
    apply h
    intro d hu hv
    by_contra! hf
    exact hn d ⟨of_decide_eq_true hu, of_decide_eq_true hv, hf⟩
  obtain ⟨d, hd⟩ := hex
  obtain ⟨a, _⟩ := K.exists_chordArc d hd
  exact ⟨a, Cut.exists_cut a⟩

namespace Marked

theorem small_leaf (h : Marked K P) (hp : P.card ≤ 1) (hch : Chordless K) :
    6 ≤ K.interiorVertices.card := by
  obtain ⟨d, hd, hp'⟩ : ∃ d, K.face d = none ∧ ∀ e ∈ P, e = d := by
    by_cases he : P.Nonempty
    · obtain ⟨d, hd⟩ := he
      exact ⟨d, h.rim _ hd, fun _ hh => Finset.card_le_one.mp hp _ hh _ hd⟩
    · obtain ⟨d, hd⟩ := K.outer_nonempty
      exact ⟨d, hd, fun x hx => (he ⟨x, hx⟩).elim⟩
  refine leafSix_of_ear earLemma V D F K h.reg h.prop hch h.len
    (K.tail d) (K.tail (K.reverse d)) (Or.inl ⟨d, hd, rfl, rfl⟩) ?_
  intro u _ hu hv
  by_contra! he
  obtain ⟨e, he, he'⟩ := h.low u (by omega)
  rw [hp' e he] at he'
  exact he'.elim hu hv

/-- A whole side of a chord costs six interiors, even before all the
chords in that side have been cut. -/
theorem six (h : Marked K P) (hp : P.card ≤ 1) : 6 ≤ K.interiorVertices.card := by
  induction eqb : K.boundaryLength using Nat.strong_induction_on generalizing V D F with
  | ind b ih =>
    by_cases hch : Chordless K
    · exact h.small_leaf hp hch
    obtain ⟨a, ⟨c⟩⟩ := has_cut hch
    have hl := c.lengths
    have hs := c.interiors
    have hp' := c.ports h
    by_cases h₁ : (c.left.marks P).card ≤ 1
    · have := ih _ (show c.L.boundaryLength < b by omega) (c.marked_left h) h₁ rfl
      omega
    · have := ih _ (show c.R.boundaryLength < b by omega) (c.marked_right h) (by omega) rfl
      omega

/-- The budget holds for both children of *any* chosen chord. -/
theorem budget (h : Marked K P) (hb : K.interiorVertices.card + 6 * P.card ≤ 14)
    {a : K.ChordArc} (c : Cut a) :
    c.L.interiorVertices.card + 6 * (c.left.marks P).card ≤ 14 ∧
    c.R.interiorVertices.card + 6 * (c.right.marks P).card ≤ 14 := by
  have := c.ports h
  have := c.interiors
  constructor
  · by_cases hr : (c.right.marks P).card ≤ 1
    · have := (c.marked_right h).six hr; omega
    · omega
  · by_cases hl : (c.left.marks P).card ≤ 1
    · have := (c.marked_left h).six hl; omega
    · omega

end Marked

/-- A recursive path decomposition, indexed by the number of leaves
and by the total number of interior vertices of its middle pieces.
Every split retains the embeddings needed by `Cut.sew`. -/
inductive Chain : {V D F : Type} → [Fintype V] → [Fintype D] → [Fintype F] →
    [DecidableEq V] → [DecidableEq D] → [DecidableEq F] →
    Disk V D F → Finset D → ℕ → ℕ → Prop where
  | leaf {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
      [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {P : Finset D}
      (h : Marked K P) (ch : Chordless K) (one : P.card = 1)
      (lower : 6 ≤ K.interiorVertices.card) (upper : K.interiorVertices.card ≤ 8) :
      Chain K P 1 0
  | middle {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
      [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {P : Finset D}
      (h : Marked K P) (ch : Chordless K) (two : P.card = 2)
      (small : K.interiorVertices.card ≤ 2) : Chain K P 0 K.interiorVertices.card
  | split {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
      [DecidableEq V] [DecidableEq D] [DecidableEq F] {K : Disk V D F} {P : Finset D}
      (h : Marked K P) {a : K.ChordArc} (c : Cut a) {i j u w : ℕ}
      (left : Chain c.L (c.left.marks P) i u)
      (right : Chain c.R (c.right.marks P) j w) : Chain K P (i+j) (u+w)

theorem Marked.chain (h : Marked K P) (hb : K.interiorVertices.card + 6 * P.card ≤ 14)
    (hn : P.Nonempty ∨ ¬ Chordless K) :
    ∃ i w, Chain K P i w ∧ i + P.card = 2 ∧ 6*i + w ≤ K.interiorVertices.card := by
  induction eqb : K.boundaryLength using Nat.strong_induction_on generalizing V D F with
  | ind b ih =>
    by_cases ch : Chordless K
    · have hp := Finset.card_pos.mpr (hn.resolve_right (not_not.mpr ch))
      by_cases ho : P.card = 1
      · have hs := h.small_leaf ho.le ch
        exact ⟨1, 0, .leaf h ch ho hs (by omega), by omega, by omega⟩
      · exact ⟨0, _, .middle h ch (by omega) (by omega), by omega, by omega⟩
    obtain ⟨a, ⟨c⟩⟩ := has_cut ch
    obtain ⟨bl, br⟩ := h.budget hb c
    obtain ⟨-, hl, hr⟩ := c.lengths
    obtain ⟨hp, pl, pr⟩ := c.ports h
    obtain ⟨i, u, l, il, ul⟩ := ih _ (show c.L.boundaryLength < b by omega)
      (c.marked_left h) bl (Or.inl (Finset.card_pos.mp pl)) rfl
    obtain ⟨j, w, r, jr, wr⟩ := ih _ (show c.R.boundaryLength < b by omega)
      (c.marked_right h) br (Or.inl (Finset.card_pos.mp pr)) rfl
    have := c.interiors
    exact ⟨_, _, .split h c l r, by omega, by omega⟩

theorem opened_chain {n : ℕ} (A : PentMap n (n + 14)) (hn : 19 ≤ n) :
    ∃ w, Chain (opened A hn) ∅ 2 w ∧
      w + ((opened A hn).boundaryOfDegree 5).card ≤ 2 := by
  let K := opened A hn
  have hd (x) : K.degree x = 4 ∨ K.degree x = 5 := by
    obtain ⟨f, hf⟩ := A.map.openedSide_vert_some A.threeConnected (by omega) x
    unfold K opened
    rw [A.map.openedDisk_degree _ _ x f hf]
    split_ifs <;> simp
  have hn' := A.map.card_rimPentagons A.threeConnected (by omega)
  have hlen : K.boundaryLength = A.map.rimPentagons.card :=
    A.map.opened_boundaryLength A.threeConnected (by omega)
  have h : Marked K ∅ := {
    reg := A.map.openedDisk_regular A.threeConnected _
    prop := A.map.openedDisk_proper A.threeConnected _
    len := by omega
    rim := by simp
    low := fun u hu => by have := hd u; omega }
  have hc := K.card_interior_add_boundary
  have hv : Fintype.card (A.map.openedSide A.threeConnected (by omega)).Verts = n + 14 :=
    A.map.card_openedVertices A.threeConnected _
  have hf : (K.boundaryOfDegree 4).card = n :=
    A.map.opened_card_degree_four A.threeConnected _
  have he := (K.boundaryLength_eq_four_add_five (fun x _ => hd x)).1
  obtain ⟨i, w, hi, hp, hw⟩ := h.chain (by simp; omega)
    (Or.inr (A.opened_not_chordless hn))
  simp only [Finset.card_empty, add_zero] at hp
  subst i
  exact ⟨w, hi, by change w + (K.boundaryOfDegree 5).card ≤ 2; omega⟩

end Pentagulation.Six.Cover
