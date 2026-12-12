import UnilluminableRooms.UnilluminableRoomsBridgeEdges

/-! Edge-connectedness of tiles and connectedness of the open room. -/

namespace UnilluminableRooms

open Set
open Relation

/-- Incident tiles in angular order about a lattice point. -/
def vertexStar (p : Pt) : List Tile :=
  let x := p.1
  let y := p.2
  if (x+y)%2=0 then
    [⟨x,y,false⟩, ⟨x,y,true⟩, ⟨x-1,y,true⟩, ⟨x-1,y,false⟩,
      ⟨x-1,y-1,true⟩, ⟨x-1,y-1,false⟩, ⟨x,y-1,false⟩, ⟨x,y-1,true⟩]
  else [⟨x,y,false⟩, ⟨x-1,y,false⟩, ⟨x-1,y-1,true⟩, ⟨x,y-1,true⟩]

theorem mem_vertexStar_iff (p : Pt) (t : Tile) : t ∈ vertexStar p ↔ p ∈ t.verts := by
  obtain ⟨x,y⟩ := p
  constructor
  · intro h
    by_cases hE : (x+y)%2=0
    · simp only [vertexStar, hE, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [mem_verts_iff, MemLin, ite_true, ite_false, Bool.false_eq_true] <;> omega
    · simp only [vertexStar, hE, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp only [mem_verts_iff, MemLin, ite_true, ite_false, Bool.false_eq_true] <;> omega
  · intro h
    have hc := mem_cand_of_mem_verts h
    simp only [cand, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_verts_iff, MemLin, ite_true, ite_false, Bool.false_eq_true] at h <;>
      unfold vertexStar <;> dsimp <;> split_ifs <;>
      simp [Tile.mk.injEq] <;> omega

/-- Two incident tiles joined through an edge having the central point as an endpoint. -/
def VertexAdj (p : Pt) (t u : Tile) : Prop :=
  p ∈ t.verts ∧ p ∈ u.verts ∧ TileAdj t u

private theorem vertexAdj_of_edge {p q : Pt} {t u : Tile} (hne : t ≠ u)
    (hpq : p ≠ q) (hp : p ∈ t.verts) (hq : q ∈ t.verts)
    (hp' : p ∈ u.verts) (hq' : q ∈ u.verts) : VertexAdj p t u :=
  ⟨hp,hp',hne,p,q,hpq,hp,hq,hp',hq'⟩

theorem tileAdj_symm {t u : Tile} (h : TileAdj t u) : TileAdj u t := by
  obtain ⟨hne,p,q,hpq,hp,hq,hp',hq'⟩ := h
  exact ⟨hne.symm,p,q,hpq,hp',hq',hp,hq⟩

theorem vertexAdj_symm {p : Pt} {t u : Tile} (h : VertexAdj p t u) : VertexAdj p u t :=
  ⟨h.2.1,h.1,tileAdj_symm h.2.2⟩

theorem vertexStar_chain (p : Pt) : (vertexStar p).IsChain (VertexAdj p) := by
  obtain ⟨x,y⟩ := p
  by_cases hE : (x+y)%2=0
  · simp only [vertexStar, hE, ite_true, List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · apply vertexAdj_of_edge (q := (x+1,y+1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x,y+1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x-1,y+1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x-1,y)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x-1,y-1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x,y-1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x+1,y-1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
  · simp only [vertexStar, hE, ite_false, List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨?_,?_,?_⟩
    · apply vertexAdj_of_edge (q := (x,y+1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x-1,y)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega
    · apply vertexAdj_of_edge (q := (x,y-1)) <;>
        simp [mem_verts_iff, MemLin, Tile.mk.injEq, Prod.mk.injEq] <;> omega

theorem vertexStar_connected {p : Pt} {t u : Tile} (ht : p ∈ t.verts) (hu : p ∈ u.verts) :
    ReflTransGen (VertexAdj p) t u := by
  let root : Tile := ⟨p.1,p.2,false⟩
  have H : ∀ v ∈ vertexStar p, ReflTransGen (VertexAdj p) root v := by
    apply (vertexStar_chain p).induction
    · intro a b hab ha
      exact ha.tail hab
    · intro hne
      have hroot : (vertexStar p).head hne = root := by
        by_cases hE : (p.1+p.2)%2=0 <;> simp [vertexStar, root, hE]
      rw [hroot]
  have h1 := H t ((mem_vertexStar_iff p t).2 ht)
  have h2 := H u ((mem_vertexStar_iff p u).2 hu)
  have h3 : ReflTransGen (VertexAdj p) t root := by
    clear ht hu h2 H
    induction h1 with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (vertexAdj_symm h)
  exact h3.trans h2

/-- Adjacent tiles both incident to a point of the plane. -/
def IncidentAdj (x : ℝ × ℝ) (t u : Tile) : Prop :=
  x ∈ t.region ∧ x ∈ u.region ∧ TileAdj t u

theorem incident_connected {x : ℝ × ℝ} {t u : Tile} (ht : x ∈ t.region) (hu : x ∈ u.region) :
    ReflTransGen (IncidentAdj x) t u := by
  by_cases h : x ∈ range toR
  · obtain ⟨p,rfl⟩ := h
    apply ReflTransGen.mono (r := VertexAdj p)
      (fun _ _ h => ⟨Tile.vertex_mem_region h.1,Tile.vertex_mem_region h.2.1,h.2.2⟩)
    exact vertexStar_connected ((Tile.lattice_mem_region_iff _ _).1 ht)
      ((Tile.lattice_mem_region_iff _ _).1 hu)
  · by_cases hne : t = u
    · subst u
      exact .refl
    · obtain ⟨p,q,hs,_,hp,hq,hp',hq'⟩ := tiles_meet_in_open_edge ht hu hne h
      exact .single ⟨ht,hu,hne,p,q,isStep_ne hs,hp,hq,hp',hq'⟩

theorem Tile.center_in_room_interior {R : Finset Tile} {t : Tile} (ht : t ∈ R) :
    t.center ∈ interior (UnilluminableRooms.region R) := by
  apply interior_mono (s := t.region)
  · intro x hx
    exact (mem_region_iff_exists _ _).2 ⟨t,ht,hx⟩
  · exact Tile.strict_interior t.center_strict

/-- A geometric interior point of the room can only meet tiles of a single component. -/
theorem incident_connected_in_room {R : Finset Tile} {x : ℝ × ℝ}
    (hx : x ∈ interior (region R)) {t u : Tile} (ht : x ∈ t.region) (hu : x ∈ u.region) :
    ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b) t u := by
  have hall := (interior_region_iff _ _).1 hx
  exact ReflTransGen.mono (r := IncidentAdj x)
    (fun _ _ h => ⟨hall _ h.1,hall _ h.2.1,h.2.2⟩) t u (incident_connected ht hu)

theorem tilesConnected_of_interior_connected (R : Finset Tile)
    (hc : IsConnected (interior (region R))) : TilesConnected R := by
  classical
  intro t ht u hu
  let reach : Tile → Prop := ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b) t
  let A := R.filter reach
  let B := R.filter (fun a => ¬ reach a)
  have hcov : interior (region R) ⊆ region A ∪ region B := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := (mem_region_iff_exists _ _).1 (interior_subset hx)
    by_cases h : reach v
    · exact Or.inl ((mem_region_iff_exists _ _).2 ⟨v,Finset.mem_filter.2 ⟨hv,h⟩,hxv⟩)
    · exact Or.inr ((mem_region_iff_exists _ _).2 ⟨v,Finset.mem_filter.2 ⟨hv,h⟩,hxv⟩)
  have hdisj : interior (region R) ∩ (region A ∩ region B) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨hx,ha,hb⟩
    obtain ⟨a,ha,hxa⟩ := (mem_region_iff_exists _ _).1 ha
    obtain ⟨b,hb,hxb⟩ := (mem_region_iff_exists _ _).1 hb
    exact (Finset.mem_filter.1 hb).2
      ((Finset.mem_filter.1 ha).2.trans (incident_connected_in_room hx hxa hxb))
  have H := (isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected)
    _ _ (isClosed_region A) (isClosed_region B) hcov hdisj
  rcases H with h | h
  · obtain ⟨v,hv,hx⟩ := (mem_region_iff_exists _ _).1 (h (Tile.center_in_room_interior hu))
    have he := Tile.strict_unique u.center_strict hx
    subst v
    exact (Finset.mem_filter.1 hv).2
  · obtain ⟨v,hv,hx⟩ := (mem_region_iff_exists _ _).1 (h (Tile.center_in_room_interior ht))
    have he := Tile.strict_unique t.center_strict hx
    subst v
    exact False.elim ((Finset.mem_filter.1 hv).2 ReflTransGen.refl)

theorem adj_midpoint_interior {R : Finset Tile} {t u : Tile}
    (ht : t ∈ R) (hu : u ∈ R) (h : TileAdj t u) :
    (t.region ∩ u.region ∩ interior (region R)).Nonempty := by
  obtain ⟨hne,p,q,hpq,hp,hq,hp',hq'⟩ := h
  have hs := isStep_of_mem hp hq hpq
  let x := midpoint ℝ (toR p) (toR q)
  have hx : x ∈ openSegment ℝ (toR p) (toR q) := midpoint_mem_openSegment _ _
  have ht' := (Tile.open_step_mem_region_iff hs hx t).2 ⟨hp,hq⟩
  have hu' := (Tile.open_step_mem_region_iff hs hx u).2 ⟨hp',hq'⟩
  refine ⟨x,⟨⟨ht',hu'⟩,?_⟩⟩
  apply (interior_region_iff _ _).2
  intro v hv
  obtain ⟨a,b,hab,H⟩ := step_exact_two hs
  have ha := (H t).1 ⟨hp,hq⟩
  have hb := (H u).1 ⟨hp',hq'⟩
  have hv' := (H v).1 ((Tile.open_step_mem_region_iff hs hx v).1 hv)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hv' with rfl | rfl <;>
    first | contradiction | exact ht | exact hu

theorem interior_connected_of_tilesConnected (R : Finset Tile) (hne : R.Nonempty)
    (hconn : TilesConnected R) : IsConnected (interior (region R)) := by
  let F : Tile → Set (ℝ × ℝ) := fun t => t.region ∩ interior (region R)
  have hF : ∀ t ∈ R, IsConnected (F t) := by
    intro t ht
    have hsub : interior t.region ⊆ F t := by
      intro x hx
      exact ⟨interior_subset hx, interior_mono (fun y hy => (mem_region_iff_exists _ _).2 ⟨t,ht,hy⟩) hx⟩
    have hcl : F t ⊆ closure (interior t.region) :=
      inter_subset_left.trans (t.region_subset_closure_strict.trans
        (closure_mono (fun _ hx => Tile.strict_interior hx)))
    have hIt : IsConnected (interior t.region) :=
      ⟨⟨t.center,Tile.strict_interior t.center_strict⟩,t.convex_region.interior.isPreconnected⟩
    exact hIt.subset_closure hsub hcl
  have heq : interior (region R) = ⋃ t ∈ (R : Set Tile), F t := by
    ext x
    simp only [mem_iUnion, F, mem_inter_iff, Finset.mem_coe]
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩ := (mem_region_iff_exists _ _).1 (interior_subset hx)
      exact ⟨t,ht,hxt,hx⟩
    · rintro ⟨t,ht,hxt,hx⟩
      exact hx
  rw [heq]
  apply IsConnected.biUnion_of_reflTransGen (by exact hne) hF
  intro t ht u hu
  refine ReflTransGen.mono (r := fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b) ?_ t u (hconn t ht u hu)
  intro a b h
  obtain ⟨x,⟨hxa,hxb⟩,hx⟩ := adj_midpoint_interior h.1 h.2.1 h.2.2
  exact ⟨⟨x,⟨hxa,hx⟩,⟨hxb,hx⟩⟩,h.1⟩

theorem bridgeConnected : BridgeConnected := by
  intro R hne
  exact ⟨tilesConnected_of_interior_connected R,interior_connected_of_tilesConnected R hne⟩

#print axioms bridgeConnected

end UnilluminableRooms
