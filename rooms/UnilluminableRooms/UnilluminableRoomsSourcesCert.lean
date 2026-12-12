import UnilluminableRooms.UnilluminableRoomsWitness

/-!
# Kernel certificates for concrete rooms without posts

For a concrete list of tiles `W`, a cyclic sequence `cyc` of lattice points and a list `S` of
lattice points, one Boolean check `chkAll W cyc S`, evaluated by the kernel, shows that `cyc` is
the boundary cycle of the union of `W`, that every B- and C-point of the union is a corner (the
corner condition, i.e. `IsPostSet _ ∅`), and that the sources are exactly the points of `S`.
A second check `chkConn W` shows that the tiles are edge-connected.  These are the checks of
`UnilluminableRooms/UnilluminableRoomsWitness.lean`, stated once for any room without posts.
-/

namespace UnilluminableRooms
namespace Sources
namespace Cert

open Witness (vertsL mem_vertsL contains_vertsL isA isA_iff adjB adjB_sound)

section Checks

variable (W : List Tile) {L : ℕ} (cyc : Fin (L + 3) → Pt) (S : List Pt)

/-- The cycle turns at `i`. -/
def turnB (i : Fin (L + 3)) : Bool := cyc (i + 1) - cyc i != cyc i - cyc (i - 1)

/-- `{p, q}` is an edge of the cycle. -/
def edgeB (p q : Pt) : Bool :=
  (List.finRange (L + 3)).any fun i =>
    (cyc i == p && cyc (i + 1) == q) || (cyc i == q && cyc (i + 1) == p)

/-- Every tile at `p` is a tile of `W`. -/
def interiorB (p : Pt) : Bool := (cand p).all fun t => !(vertsL t).contains p || W.contains t

/-- The cycle is injective. -/
def chkInj : Bool := (List.finRange (L + 3)).all fun i => (List.finRange (L + 3)).all fun j =>
  i == j || cyc i != cyc j

/-- Each edge of the cycle lies in exactly one tile of `W`. -/
def chkCyc : Bool := (List.finRange (L + 3)).all fun i => cyc i != cyc (i + 1) &&
  (W.filter fun t => (vertsL t).contains (cyc i) && (vertsL t).contains (cyc (i + 1))).length == 1

/-- Every other edge of a tile of `W` lies in a second tile of `W`. -/
def chkOth : Bool := W.all fun t => (vertsL t).all fun p => (vertsL t).all fun q =>
  p == q || edgeB cyc p q || W.any fun t' => t' != t && (vertsL t').contains p && (vertsL t').contains q

/-- Every vertex of a tile of `W` is an A-point or a turning point of the cycle. -/
def chkCor : Bool := W.all fun t => (vertsL t).all fun p =>
  isA p || (List.finRange (L + 3)).any fun i => cyc i == p && turnB cyc i

/-- The interior A-points are among `S`, and the points of `S` are interior A-points. -/
def chkSrc : Bool :=
  (W.all fun t => (vertsL t).all fun p => !isA p || !interiorB W p || S.contains p) &&
    S.all fun p => isA p && interiorB W p

/-- All the checks. -/
def chkAll : Bool := chkInj cyc && chkCyc W cyc && chkOth W cyc && chkCor W cyc && chkSrc W S

/-- Each tile of `W` after the first shares an edge with an earlier one. -/
def chkConn : Bool := (List.range (W.length - 1)).all fun k => (List.range (k + 1)).any fun j =>
  adjB (W.getD j ⟨0, 0, false⟩) (W.getD (k + 1) ⟨0, 0, false⟩)

end Checks

variable {W : List Tile} {L : ℕ} {cyc : Fin (L + 3) → Pt} {S : List Pt}

theorem mem_toFinset (t : Tile) : t ∈ W.toFinset ↔ t ∈ W := List.mem_toFinset

theorem interiorB_iff (p : Pt) : interiorB W p = true ↔ IsInteriorPt W.toFinset p := by
  unfold interiorB IsInteriorPt
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have := h t (mem_cand_of_mem_verts ht)
    rw [(contains_vertsL p t).2 ht] at this
    simpa [mem_toFinset] using this
  · intro h t _
    by_cases ht : p ∈ t.verts
    · have := (mem_toFinset t).1 (h t ht)
      simp [this]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, contains_vertsL]
      exact Or.inl ht

theorem checks (h : chkAll W cyc S = true) :
    chkInj cyc = true ∧ chkCyc W cyc = true ∧ chkOth W cyc = true ∧ chkCor W cyc = true ∧
      chkSrc W S = true := by
  simpa [chkAll, Bool.and_eq_true, and_assoc] using h

/-- The cycle is the boundary cycle of the union of `W`. -/
theorem cycle (h : chkAll W cyc S = true) : IsBdryCycle W.toFinset cyc where
  inj := by
    intro i j hij
    have h1 := (List.all_eq_true.1 (checks h).1) i (List.mem_finRange i)
    have h2 := (List.all_eq_true.1 h1) j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd hij h2
  bd := by
    intro p q
    constructor
    · rintro ⟨hne, t, ⟨ht, hp, hq⟩, hu⟩
      have h1 := (List.all_eq_true.1 (checks h).2.2.1) t ((mem_toFinset t).1 ht)
      have h2 := (List.all_eq_true.1 h1) p ((mem_vertsL p t).1 hp)
      have h3 := (List.all_eq_true.1 h2) q ((mem_vertsL q t).1 hq)
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
        ne_eq, contains_vertsL] at h3
      rcases h3 with (h3 | h3) | ⟨t', ht', ⟨hne', hp'⟩, hq'⟩
      · exact absurd h3 hne
      · unfold edgeB at h3
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at h3
        exact h3
      · exact absurd (hu t' ⟨(mem_toFinset t').2 ht', hp', hq'⟩) hne'
    · rintro ⟨i, hi⟩
      have h1 := (List.all_eq_true.1 (checks h).2.1) i (List.mem_finRange i)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
      obtain ⟨hne, hlen⟩ := h1
      obtain ⟨t0, ht0⟩ := List.length_eq_one_iff.1 hlen
      have key : ∀ t, (t ∈ W.toFinset ∧ cyc i ∈ t.verts ∧ cyc (i + 1) ∈ t.verts) ↔ t = t0 := by
        intro t
        have hm : t ∈ W.filter (fun t => (vertsL t).contains (cyc i) &&
            (vertsL t).contains (cyc (i + 1))) ↔ t ∈ W ∧ ((vertsL t).contains (cyc i) &&
            (vertsL t).contains (cyc (i + 1))) = true := List.mem_filter
        rw [ht0, List.mem_singleton, Bool.and_eq_true, contains_vertsL, contains_vertsL] at hm
        rw [mem_toFinset]
        exact hm.symm
      have hE : IsBdryEdge W.toFinset (cyc i) (cyc (i + 1)) :=
        ⟨hne, t0, (key t0).2 rfl, fun t ht => (key t).1 ht⟩
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE
      · exact hE.symm

/-- The corner condition. -/
theorem corners (h : chkAll W cyc S = true) : IsPostSet W.toFinset ∅ := by
  refine ⟨fun p hp => absurd hp (Finset.notMem_empty p), fun p hA hin _ => ?_⟩
  obtain ⟨t, ht, hpt⟩ := hin
  have h1 := (List.all_eq_true.1 (checks h).2.2.2.1) t ((mem_toFinset t).1 ht)
  have h2 := (List.all_eq_true.1 h1) p ((mem_vertsL p t).1 hpt)
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with h2 | ⟨i, hi, hti⟩
  · exact absurd ((isA_iff p).1 h2) hA
  · rw [(cycle h).corner_iff]
    refine ⟨i, hi.symm, ?_⟩
    unfold turnB at hti
    simpa using hti

/-- The sources are the points of `S`. -/
theorem sources (h : chkAll W cyc S = true) : {s | IsSource W.toFinset s} = {s | s ∈ S} := by
  have hs := (checks h).2.2.2.2
  unfold chkSrc at hs
  rw [Bool.and_eq_true] at hs
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hint⟩
    have hsum : (s.1 + s.2) % 2 = 0 := by obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ := hA; omega
    have ht0 : (⟨s.1, s.2, false⟩ : Tile) ∈ cand s := by simp [cand]
    have hs0 := mem_verts_of_cand hsum ht0
    have h1 := (List.all_eq_true.1 hs.1) _ ((mem_toFinset _).1 (hint _ hs0))
    have h2 := (List.all_eq_true.1 h1) s ((mem_vertsL _ _).1 hs0)
    rw [(isA_iff s).2 hA, (interiorB_iff s).2 hint] at h2
    simpa using h2
  · intro hS
    have h2 := (List.all_eq_true.1 hs.2) s hS
    rw [Bool.and_eq_true, isA_iff, interiorB_iff] at h2
    exact h2

/-- Edge-connectedness. -/
theorem connected (h : chkConn W = true) : TilesConnected W.toFinset := by
  let r := fun a b => a ∈ W.toFinset ∧ b ∈ W.toFinset ∧ TileAdj a b
  have getD_mem : ∀ k, k < W.length → W.getD k ⟨0, 0, false⟩ ∈ W.toFinset := by
    intro k hk
    rw [mem_toFinset, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem _
  have reach : ∀ k, k < W.length →
      Relation.ReflTransGen r (W.getD 0 ⟨0, 0, false⟩) (W.getD k ⟨0, 0, false⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | k
      · exact Relation.ReflTransGen.refl
      · have h1 := (List.all_eq_true.1 h) k (List.mem_range.2 (by omega))
        obtain ⟨j, hj, hadj⟩ := List.any_eq_true.1 h1
        have hj' := List.mem_range.1 hj
        exact (ih j (by omega) (by omega)).tail ⟨getD_mem j (by omega), getD_mem _ hk,
          adjB_sound hadj⟩
  have hsymm : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc', hne, p, q, hpq, h1, h2, h3, h4⟩ := hbc
      exact Relation.ReflTransGen.head ⟨hc', hb, fun e => hne e.symm, p, q, hpq, h3, h4, h1, h2⟩ ih
  have hidx : ∀ t ∈ W.toFinset, ∃ k < W.length, W.getD k ⟨0, 0, false⟩ = t := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ((mem_toFinset t).1 ht)
    exact ⟨k, hk, List.getD_eq_getElem _ _ hk⟩
  intro t ht u hu
  obtain ⟨a, ha, rfl⟩ := hidx t ht
  obtain ⟨b, hb, rfl⟩ := hidx u hu
  exact (hsymm _ _ (reach a ha)).trans (reach b hb)

end Cert
end Sources
end UnilluminableRooms
