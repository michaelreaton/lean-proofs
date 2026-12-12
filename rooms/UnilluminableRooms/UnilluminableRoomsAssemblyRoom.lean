import UnilluminableRooms.UnilluminableRoomsAssemblyStatement

/-!
# Rooms with holes: the boundary from local degrees

* `boundaryIsDisjointCycles_of_degree`: if every lattice point that lies on a boundary edge of a
  finite union of tiles `R` lies on exactly two of them, the boundary of `R` consists of
  pairwise disjoint simple closed polygons (`BoundaryIsDisjointCycles R`).  The proof uses
  Mathlib's decomposition of a graph of maximum degree two into cycles
  (`SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`).
* `boundaryIsSimpleCycle_iff`: one polygon is the hole-free notion `BoundaryIsSimpleCycle` of
  the earlier statement files.
-/

namespace UnilluminableRooms
namespace Assembly

open SimpleGraph

/-- With exactly one polygon, `BoundaryIsDisjointCycles` is `BoundaryIsSimpleCycle`. -/
theorem boundaryIsSimpleCycle_iff (R : Finset Tile) :
    BoundaryIsSimpleCycle R ↔
      ∃ (len : Fin 1 → ℕ) (v : (i : Fin 1) → Fin (len i + 3) → Pt),
        (∀ i, Function.Injective (v i)) ∧
        ∀ p q : Pt, IsBdryEdge R p q ↔
          ∃ (i : Fin 1) (k : Fin (len i + 3)),
            (v i k = p ∧ v i (k + 1) = q) ∨ (v i k = q ∧ v i (k + 1) = p) := by
  constructor
  · rintro ⟨n, v, hinj, hb⟩
    refine ⟨fun _ => n, fun _ => v, fun _ => hinj, fun p q => ?_⟩
    rw [hb]
    constructor
    · rintro ⟨k, h⟩; exact ⟨0, k, h⟩
    · rintro ⟨_, k, h⟩; exact ⟨k, h⟩
  · rintro ⟨len, v, hinj, hb⟩
    refine ⟨len 0, v 0, hinj 0, fun p q => ?_⟩
    rw [hb]
    constructor
    · rintro ⟨i, k, h⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩; exact ⟨0, k, h⟩

/-- A hole-free room on `T` (`IsRoomOnT`) is a room (`IsRoom`). -/
theorem isRoom_of_isRoomOnT {R : Finset Tile} (h : IsRoomOnT R) : IsRoom R := by
  obtain ⟨hne, hc, hb⟩ := h
  refine ⟨hne, hc, ?_⟩
  obtain ⟨len, v, hinj, hbd⟩ := (boundaryIsSimpleCycle_iff R).1 hb
  exact ⟨1, len, v, hinj, fun i j _ _ hij => absurd (Subsingleton.elim i j) hij, hbd⟩

theorem isBdryEdge_symm {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) : IsBdryEdge R q p := by
  obtain ⟨hne, t, ⟨ht, h1, h2⟩, hu⟩ := h
  exact ⟨hne.symm, t, ⟨ht, h2, h1⟩, fun t' ⟨a, b, c⟩ => hu t' ⟨a, c, b⟩⟩

/-- The lattice points of the tiles of `R`. -/
def vertsOf (R : Finset Tile) : Finset Pt := R.biUnion Tile.verts

theorem mem_vertsOf_of_bdry {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) :
    p ∈ vertsOf R := by
  obtain ⟨_, t, ⟨ht, h1, _⟩, _⟩ := h
  exact Finset.mem_biUnion.2 ⟨t, ht, h1⟩

/-- The boundary graph on the lattice points of `R`. -/
def bdryGraph (R : Finset Tile) : SimpleGraph {p // p ∈ vertsOf R} where
  Adj a b := IsBdryEdge R a.1 b.1
  symm := ⟨fun _ _ h => isBdryEdge_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem neighborSet_ncard (R : Finset Tile) (a : {p // p ∈ vertsOf R}) :
    ((bdryGraph R).neighborSet a).ncard = {q : Pt | IsBdryEdge R a.1 q}.ncard := by
  have : {q : Pt | IsBdryEdge R a.1 q} = Subtype.val '' (bdryGraph R).neighborSet a := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · intro h
      exact ⟨⟨q, mem_vertsOf_of_bdry (isBdryEdge_symm h)⟩, h, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact hb
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- **Local criterion.** If every boundary point lies on exactly two boundary edges, the boundary
consists of pairwise disjoint simple closed polygons. -/
theorem boundaryIsDisjointCycles_of_degree (R : Finset Tile)
    (hdeg : ∀ p : Pt, (∃ q, IsBdryEdge R p q) → {q : Pt | IsBdryEdge R p q}.ncard = 2) :
    BoundaryIsDisjointCycles R := by
  classical
  set G := bdryGraph R with hG
  have hcyc : G.IsCycles := by
    intro a ha
    rw [neighborSet_ncard]
    obtain ⟨b, hb⟩ := ha
    exact hdeg a.1 ⟨b.1, hb⟩
  -- the components carrying an edge
  let Cs : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c => ∃ a, G.connectedComponentMk a = c ∧ (G.neighborSet a).Nonempty
  let e := Cs.equivFin.symm
  have hpick : ∀ i : Fin Cs.card, ∃ a, G.connectedComponentMk a = (e i).1 ∧
      (G.neighborSet a).Nonempty := fun i => (Finset.mem_filter.1 (e i).2).2
  choose a ha hn using hpick
  have hw : ∀ i, ∃ w : G.Walk (a i) (a i), w.IsCycle ∧ w.toSubgraph.verts = (e i).1.supp :=
    fun i => hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (by rw [ConnectedComponent.mem_supp_iff]; exact ha i) (hn i)
  choose w hwc hwv using hw
  have h3 : ∀ i, 3 ≤ (w i).length := fun i => (hwc i).three_le_length
  let len : Fin Cs.card → ℕ := fun i => (w i).length - 3
  have hlen : ∀ i, len i + 3 = (w i).length := fun i => by simp only [len]; have := h3 i; omega
  let v : (i : Fin Cs.card) → Fin (len i + 3) → Pt := fun i k => ((w i).getVert k.val).1
  -- consecutive indices
  have hsucc : ∀ i (k : Fin (len i + 3)), (w i).getVert (k + 1).val = (w i).getVert (k.val + 1) := by
    intro i k
    by_cases hk : k.val + 1 < len i + 3
    · rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
    · have hk' : k.val + 1 = len i + 3 := by omega
      have : k = Fin.last _ := Fin.ext (by simp; omega)
      subst this
      rw [Fin.last_add_one, Fin.val_zero, hk', hlen, SimpleGraph.Walk.getVert_length,
        SimpleGraph.Walk.getVert_zero]
  -- the vertices of a cycle lie in its component
  have hcomp : ∀ i n, G.connectedComponentMk ((w i).getVert n) = (e i).1 := by
    intro i n
    have : (w i).getVert n ∈ (w i).toSubgraph.verts :=
      (SimpleGraph.Walk.mem_verts_toSubgraph _).2 (SimpleGraph.Walk.getVert_mem_support _ _)
    rw [hwv i, ConnectedComponent.mem_supp_iff] at this
    exact this
  refine ⟨Cs.card, len, v, ?_, ?_, ?_⟩
  · -- each polygon is simple
    intro i k k' hkk'
    have := (hwc i).getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := hlen i; omega)
      (by simp only [Set.mem_ofPred_eq]; have := hlen i; omega) (Subtype.val_injective hkk')
    exact Fin.ext this
  · -- distinct polygons are disjoint
    intro i j k k' hij hkk'
    apply hij
    have h1 := hcomp i k.val
    have h2 := hcomp j k'.val
    have : (w i).getVert k.val = (w j).getVert k'.val := Subtype.val_injective hkk'
    rw [this, h2] at h1
    exact e.injective (Subtype.val_injective h1.symm)
  · intro p q
    constructor
    · intro hpq
      have hp := mem_vertsOf_of_bdry hpq
      have hq := mem_vertsOf_of_bdry (isBdryEdge_symm hpq)
      have hadj : G.Adj ⟨p, hp⟩ ⟨q, hq⟩ := hpq
      -- the component of `p`
      have hmem : G.connectedComponentMk ⟨p, hp⟩ ∈ Cs :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p, hp⟩, rfl, ⟨⟨q, hq⟩, hadj⟩⟩
      set i := e.symm ⟨_, hmem⟩ with hi
      have hei : (e i).1 = G.connectedComponentMk ⟨p, hp⟩ := by simp [hi]
      have hpv : (⟨p, hp⟩ : {x // x ∈ vertsOf R}) ∈ (w i).support := by
        rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hwv i, hei]; rfl
      -- the two neighbours of `p` on the cycle are all its neighbours
      have hsub : (w i).toSubgraph.neighborSet ⟨p, hp⟩ ⊆ G.neighborSet ⟨p, hp⟩ :=
        (w i).toSubgraph.neighborSet_subset _
      have heq : (w i).toSubgraph.neighborSet ⟨p, hp⟩ = G.neighborSet ⟨p, hp⟩ := by
        apply Set.eq_of_subset_of_ncard_le hsub
        rw [(hwc i).ncard_neighborSet_toSubgraph_eq_two hpv, hcyc ⟨⟨q, hq⟩, hadj⟩]
      have hq' : (⟨q, hq⟩ : {x // x ∈ vertsOf R}) ∈ (w i).toSubgraph.neighborSet ⟨p, hp⟩ := by
        rw [heq]; exact hadj
      obtain ⟨n, hn, hnl⟩ := (SimpleGraph.Walk.toSubgraph_adj_iff _).1 hq'
      refine ⟨i, ⟨n, by rw [hlen]; exact hnl⟩, ?_⟩
      simp only [v, hsucc]
      rcases Sym2.eq_iff.1 hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [h1], by rw [h2]⟩
      · right; exact ⟨by rw [h1], by rw [h2]⟩
    · rintro ⟨i, k, h⟩
      have hadj : G.Adj ((w i).getVert k.val) ((w i).getVert (k.val + 1)) :=
        (w i).adj_getVert_succ (by rw [← hlen]; exact k.2)
      have hb : IsBdryEdge R (v i k) (v i (k + 1)) := by
        simp only [v, hsucc]; exact hadj
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hb
      · rw [← h1, ← h2]; exact isBdryEdge_symm hb

end Assembly
end UnilluminableRooms
