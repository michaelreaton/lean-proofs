import UnilluminableRooms.UnilluminableRoomsAssemblyLinks

/-!
# Graphs of assemblies: every square-free connected grid graph occurs

`isAssembly_build`: for a finite nonempty set `U ⊆ ℤ²` whose grid graph is connected and has no
unit square, the parity construction `build π U` (modules at `4u`, `u ∈ U`, one connector for
each grid edge) is an assembly in the sense of `IsAssembly`, with sources `4U`.

`squareFreeOccurs`: hence `gridGraph U` is a graph of an assembly (`SquareFreeOccurs`).
-/

namespace UnilluminableRooms
namespace Assembly

/-- The occupancy test of `U`. -/
abbrev occU (U : Finset Pt) : Pt → Bool := fun x => decide (x ∈ U)

/-- The sources of the construction. -/
def SOf (U : Finset Pt) : Finset Pt := U.image (sc 4)

/-- The module at a source. -/
def MOf (π : Bool) (U : Finset Pt) (s : Pt) : Finset Tile := moduleT π (occU U) (gOf s)

/-- The connectors of the construction. -/
def COf (π : Bool) (U : Finset Pt) : Finset (Finset Tile) :=
  (edgesOf U).image fun e => connT π (occU U) e.1 e.2

theorem MOf_sc (π : Bool) (U : Finset Pt) (u : Pt) : MOf π U (sc 4 u) = moduleT π (occU U) u := by
  simp only [MOf, gOf_sc]

theorem meets_of_inEdge {X Y : Finset Tile} {p q : Pt} (h : MeetsInEdge X Y p q) : Meets X Y :=
  ⟨p, (h.2.1 p).2 (Or.inl rfl)⟩

theorem joins_symm {M : Pt → Finset Tile} {K : Finset Tile} {a b : Pt} (h : Joins M K a b) :
    Joins M K b a := ⟨h.1.symm, h.2.2, h.2.1⟩

section

variable (π : Bool) {U : Finset Pt}

theorem occ_of_edge {e : Pt × Fin 4} (he : e ∈ edgesOf U) :
    occU U e.1 = true ∧ (e.2 = 0 ∨ e.2 = 1) ∧ occU U (e.1 + d4 e.2) = true := by
  obtain ⟨hu, hj, hv⟩ := mem_edgesOf.1 he
  exact ⟨by simpa using hu, hj, by simpa using hv⟩

theorem joins_edge {e : Pt × Fin 4} (he : e ∈ edgesOf U) :
    Joins (MOf π U) (connT π (occU U) e.1 e.2) (sc 4 e.1) (sc 4 (e.1 + d4 e.2)) := by
  obtain ⟨hu, hj, hv⟩ := occ_of_edge he
  refine ⟨sc4_ne e.1 e.2, ?_, ?_⟩
  · rw [MOf_sc]; exact meets_of_inEdge (contact_left π _ e.1 hj hu hv)
  · rw [MOf_sc]; exact meets_of_inEdge (contact_right π _ e.1 hj hu hv)

theorem module_sub_build {u : Pt} (hu : u ∈ U) : moduleT π (occU U) u ⊆ build π U := by
  intro t ht
  unfold build
  exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, ht⟩)

theorem conn_sub_build {e : Pt × Fin 4} (he : e ∈ edgesOf U) :
    connT π (occU U) e.1 e.2 ⊆ build π U := by
  intro t ht
  unfold build
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, ht⟩)

/-- Walks in the grid graph, as chains of grid edges. -/
theorem grid_walk (hc : (gridGraph U).Connected) (r : Pt → Pt → Prop)
    (hstep : ∀ e ∈ edgesOf U, r e.1 (e.1 + d4 e.2) ∧ r (e.1 + d4 e.2) e.1)
    {u u' : Pt} (hu : u ∈ U) (hu' : u' ∈ U) : Relation.ReflTransGen r u u' := by
  have h := hc.preconnected ⟨u, hu⟩ ⟨u', hu'⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  refine h.lift (fun a : U => a.1) (fun a b hab => ?_)
  show r a.1 b.1
  obtain ⟨k, hk⟩ := (gridAdj_iff _ _).1 hab
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := edge_of_adj a.2 b.2 hk
  · rw [← h1, ← h2]; exact (hstep e he).1
  · rw [← h1, ← h2]; exact (hstep e he).2

/-! ### The tiles of the construction are connected -/

theorem module_chain {u : Pt} (hu : u ∈ U) {t : Tile} (ht : t ∈ moduleT π (occU U) u) :
    TRel (build π U) (secP (sc 4 u) 0) t := by
  have hsub := module_sub_build π hu
  have hR : ∀ k, secP (sc 4 u) k ∈ build π U := fun k => hsub (by
    unfold moduleT
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))
  have ht' := ht
  unfold moduleT at ht'
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht'
  rcases ht' with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact fan_chain (sc4_even u) hR m
  · obtain ⟨m, hadj⟩ := wing_adj π (occU U) u k
    exact (fan_chain (sc4_even u) hR m).tail ⟨hR m, hsub ht, hadj⟩

/-- A tile of a connector is linked to the modules at both ends of its grid edge. -/
theorem conn_chain_ends {e : Pt × Fin 4} (he : e ∈ edgesOf U) {t : Tile}
    (ht : t ∈ connT π (occU U) e.1 e.2) :
    TRel (build π U) (secP (sc 4 e.1) 0) t ∧
      TRel (build π U) (secP (sc 4 (e.1 + d4 e.2)) 0) t := by
  obtain ⟨hu, hj, hv⟩ := occ_of_edge he
  have hU1 := (mem_edgesOf.1 he).1
  have hU2 := (mem_edgesOf.1 he).2.2
  have hK := isConnector_connT π (occU U) e.1 hj
  have hKR := conn_sub_build π he
  have link : ∀ {v : Pt}, v ∈ U → ∀ {p q : Pt},
      MeetsInEdge (connT π (occU U) e.1 e.2) (moduleT π (occU U) v) p q →
      TRel (build π U) (secP (sc 4 v) 0) t := by
    intro v hvU p q h
    obtain ⟨hpq, -, ⟨t1, ht1, h11, h12⟩, ⟨t2, ht2, h21, h22⟩⟩ := h
    have hne : t2 ≠ t1 := by
      rintro rfl
      exact Finset.disjoint_left.1 (module_conn_disj (π := π) (occ := occU U) (u := v)
        (u' := e.1) hj) ht2 ht1
    exact ((module_chain π hvU ht2).tail ⟨module_sub_build π hvU ht2, hKR ht1,
      ⟨hne, p, q, hpq, h21, h22, h11, h12⟩⟩).trans (conn_chain hKR hK ht1 ht)
  exact ⟨link hU1 (contact_left π _ e.1 hj hu hv), link hU2 (contact_right π _ e.1 hj hu hv)⟩

theorem build_tilesConnected (hc : (gridGraph U).Connected) : TilesConnected (build π U) := by
  -- every tile is linked to the anchor tile of some module
  have anchor : ∀ t ∈ build π U, ∃ u ∈ U, TRel (build π U) (secP (sc 4 u) 0) t := by
    intro t ht
    have ht' := ht
    unfold build at ht'
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at ht'
    rcases ht' with ⟨u, hu, htu⟩ | ⟨e, he, hte⟩
    · exact ⟨u, hu, module_chain π hu htu⟩
    · exact ⟨e.1, (mem_edgesOf.1 he).1, (conn_chain_ends π he hte).1⟩
  -- anchors of all modules are linked
  have anchors : ∀ u ∈ U, ∀ u' ∈ U,
      TRel (build π U) (secP (sc 4 u) 0) (secP (sc 4 u') 0) := by
    intro u hu u' hu'
    have hw := grid_walk hc (fun a b => TRel (build π U) (secP (sc 4 a) 0) (secP (sc 4 b) 0))
      (fun e he => by
        have ht := near_mem_connT π (occU U) e.1 e.2
        obtain ⟨h1, h2⟩ := conn_chain_ends π he ht
        exact ⟨h1.trans (trel_symm h2), h2.trans (trel_symm h1)⟩) hu hu'
    clear hu'
    induction hw with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.trans hbc
  intro t ht t' ht'
  obtain ⟨u, hu, h1⟩ := anchor t ht
  obtain ⟨u', hu', h2⟩ := anchor t' ht'
  exact (trel_symm h1).trans ((anchors u hu u' hu').trans h2)

/-! ### The assembly -/

theorem isAssembly_build (hne : U.Nonempty) (hc : (gridGraph U).Connected)
    (hU : SquareFree U) : IsAssembly (build π U) (SOf U) (MOf π U) (COf π U) where
  nonempty := hne.image _
  module := by
    intro s hs
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
    rw [MOf_sc]
    exact isModuleAt_moduleT π _ u
  connector := by
    intro K hK
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
    exact isConnector_connT π _ e.1 (mem_edgesOf.1 he).2.1
  union := by
    intro t
    unfold build SOf COf
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (⟨u, hu, ht⟩ | ⟨e, he, ht⟩)
      · exact Or.inl ⟨sc 4 u, ⟨u, hu, rfl⟩, by rw [MOf_sc]; exact ht⟩
      · exact Or.inr ⟨_, ⟨e, he, rfl⟩, ht⟩
    · rintro (⟨s, ⟨u, hu, rfl⟩, ht⟩ | ⟨K, ⟨e, he, rfl⟩, ht⟩)
      · rw [MOf_sc] at ht; exact Or.inl ⟨u, hu, ht⟩
      · exact Or.inr ⟨e, he, ht⟩
  disj_mm := by
    intro s hs s' hs' hne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hs'
    rw [MOf_sc, MOf_sc]
    exact moduleT_disj fun h => hne (by rw [h])
  disj_mk := by
    intro s hs K hK
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
    rw [MOf_sc]
    exact module_conn_disj (mem_edgesOf.1 he).2.1
  disj_kk := by
    intro K hK K' hK' hne
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hK'
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨e1, e2⟩ := conn_eq_of_mem (mem_edgesOf.1 he).2.1 (mem_edgesOf.1 he').2.1 h1 h2
    exact hne (by rw [e1, e2])
  contact := by
    intro K hK
    obtain ⟨⟨u, j⟩, he, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨hu, hj, hv⟩ := occ_of_edge he
    have hU1 := (mem_edgesOf.1 he).1
    have hU2 := (mem_edgesOf.1 he).2.2
    simp only at hu hj hv hU1 hU2 ⊢
    refine ⟨sc 4 u, Finset.mem_image_of_mem _ hU1, sc 4 (u + d4 j), Finset.mem_image_of_mem _ hU2,
      sc4_ne u j, qOf u j, cenT π u j + d4 (j + 2), cenT π u j + d4 j, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isA_iff]
      obtain ⟨x, y⟩ := u
      rcases hj with rfl | rfl <;> simp [qOf, sc, d4] <;> omega
    · rw [MOf_sc]; exact contact_left π _ u hj hu hv
    · rw [MOf_sc]; exact contact_right π _ u hj hu hv
    · rw [MOf_sc, MOf_sc]; exact modules_meet_exactly π _ u hj hu hv
    · intro s hs hm
      obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hs
      rw [MOf_sc] at hm
      rcases conn_meets_only π _ u hj hu hv u' hm with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  no_other_mm := by
    intro s hs s' hs' hne hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hs'
    rw [MOf_sc, MOf_sc] at hm
    obtain ⟨x, h1, h2⟩ := hm
    rw [inRoom_moduleT] at h1 h2
    obtain ⟨k, hk⟩ := mod_close h1 h2 fun h => hne (by rw [h])
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := edge_of_adj hu hu' hk
    · refine ⟨_, Finset.mem_image_of_mem _ he, ?_⟩
      rw [← h2, ← h1]
      exact joins_edge π he
    · refine ⟨_, Finset.mem_image_of_mem _ he, ?_⟩
      rw [← h2, ← h1]
      exact joins_symm (joins_edge π he)
  no_other_kk := by
    intro K hK K' hK' hne hm
    obtain ⟨⟨u, j⟩, he, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨⟨u', j'⟩, he', rfl⟩ := Finset.mem_image.1 hK'
    have hj := (mem_edgesOf.1 he).2.1
    have hj' := (mem_edgesOf.1 he').2.1
    simp only at hj hj' hne ⊢
    obtain ⟨x, h1, h2⟩ := hm
    rw [inRoom_connT π _ _ hj] at h1
    rw [inRoom_connT π _ _ hj'] at h2
    rcases cen_close π u u' hj hj' x h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, h | h⟩
    · exact hne rfl
    · subst h; exact not_square_edges hU hj he he'
    · subst h; exact not_square_edges hU hj' he' he
  connected := by
    intro s hs s' hs'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hs'
    have hw := grid_walk hc
      (fun a b => Relation.ReflTransGen
        (fun a b => a ∈ SOf U ∧ b ∈ SOf U ∧ ∃ K ∈ COf π U, Joins (MOf π U) K a b)
        (sc 4 a) (sc 4 b))
      (fun e he => by
        have hm1 : sc 4 e.1 ∈ SOf U := Finset.mem_image_of_mem _ (mem_edgesOf.1 he).1
        have hm2 : sc 4 (e.1 + d4 e.2) ∈ SOf U :=
          Finset.mem_image_of_mem _ (mem_edgesOf.1 he).2.2
        have hK := Finset.mem_image_of_mem (fun e => connT π (occU U) e.1 e.2) he
        exact ⟨.single ⟨hm1, hm2, _, hK, joins_edge π he⟩,
          .single ⟨hm2, hm1, _, hK, joins_symm (joins_edge π he)⟩⟩) hu hu'
    clear hu' hs'
    induction hw with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.trans hbc
  room := by
    obtain ⟨u, hu⟩ := hne
    refine ⟨⟨⟨secP (sc 4 u) 0, module_sub_build π hu ?_⟩, build_tilesConnected π hc,
      boundaryIsDisjointCycles_of_degree _ fun p h => build_degree hU p h⟩, build_corner hU⟩
    unfold moduleT
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
  sources := by
    intro p
    rw [build_source hU, SOf, Finset.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
  flats := by
    intro p
    rw [build_flat hU]
    constructor
    · rintro ⟨u, hu, j, hj, hv, rfl⟩
      have he : (u, j) ∈ edgesOf U := mem_edgesOf.2 ⟨hu, hj, hv⟩
      obtain ⟨hu', -, hv'⟩ := occ_of_edge he
      refine ⟨_, Finset.mem_image_of_mem _ he, sc 4 u, Finset.mem_image_of_mem _ hu,
        sc 4 (u + d4 j), Finset.mem_image_of_mem _ hv, joins_edge π he, ?_⟩
      rw [MOf_sc, MOf_sc]
      exact modules_meet_exactly π _ u hj hu' hv'
    · rintro ⟨K, hK, s₁, hs₁, s₂, hs₂, hJ, hX⟩
      obtain ⟨⟨u, j⟩, he, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨hu', hj, hv'⟩ := occ_of_edge he
      obtain ⟨hU1, -, hU2⟩ := mem_edgesOf.1 he
      simp only at hu' hj hv' hU1 hU2 hJ
      refine ⟨u, hU1, j, hj, hU2, ?_⟩
      obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hs₁
      obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hs₂
      obtain ⟨hne, hm1, hm2⟩ := hJ
      simp only [MOf_sc] at hm1 hm2 hX
      have hq := modules_meet_exactly π _ u hj hu' hv'
      have key : ∀ x y, ((x = u ∧ y = u + d4 j) ∨ (x = u + d4 j ∧ y = u)) →
          MeetsExactlyIn (moduleT π (occU U) x) (moduleT π (occU U) y) p → p = qOf u j := by
        rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) hX <;> rw [h1, h2] at hX
        · exact (hq p).1 ((hX p).2 rfl)
        · exact (hq p).1 (((hX p).2 rfl).symm)
      rcases conn_meets_only π _ u hj hu' hv' v₁ hm1 with h1 | h1 <;>
        rcases conn_meets_only π _ u hj hu' hv' v₂ hm2 with h2 | h2 <;>
        rw [h1, h2] at hne hX
      · exact absurd rfl hne
      · exact key u (u + d4 j) (Or.inl ⟨rfl, rfl⟩) hX
      · exact key (u + d4 j) u (Or.inr ⟨rfl, rfl⟩) hX
      · exact absurd rfl hne

end

/-- (c), first half: every finite nonempty connected induced subgraph of the grid without a
unit square is a graph of an assembly. -/
theorem squareFreeOccurs : SquareFreeOccurs := by
  intro U hne hc hU
  classical
  refine ⟨build true U, SOf U, MOf true U, COf true U, isAssembly_build true hne hc hU, ?_⟩
  let φ : U ≃ SOf U := Equiv.ofBijective (fun u => ⟨sc 4 u.1, Finset.mem_image_of_mem _ u.2⟩)
    ⟨fun a b h => Subtype.ext (sc4_inj (congrArg Subtype.val h)), fun s => by
      obtain ⟨u, hu, hs⟩ := Finset.mem_image.1 s.2
      exact ⟨⟨u, hu⟩, Subtype.ext hs⟩⟩
  let fE : {e // e ∈ edgesOf U} → (gridGraph U).edgeSet := fun e =>
    ⟨s(⟨e.1.1, (mem_edgesOf.1 e.2).1⟩, ⟨e.1.1 + d4 e.1.2, (mem_edgesOf.1 e.2).2.2⟩),
      (SimpleGraph.mem_edgeSet _).2 ((gridAdj_iff _ _).2 ⟨e.1.2, rfl⟩)⟩
  let fC : {e // e ∈ edgesOf U} → COf true U := fun e =>
    ⟨connT true (occU U) e.1.1 e.1.2, Finset.mem_image_of_mem _ e.2⟩
  have hd : ∀ j k : Fin 4, (j = 0 ∨ j = 1) → (k = 0 ∨ k = 1) → d4 j + d4 k ≠ 0 := by decide
  have fE_inj : Function.Injective fE := by
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, k⟩, hb⟩ h
    have h' := congrArg Subtype.val h
    simp only [fE, Sym2.eq_iff, Subtype.mk.injEq] at h'
    have hj := (mem_edgesOf.1 ha).2.1
    have hk := (mem_edgesOf.1 hb).2.1
    simp only at hj hk
    rcases h' with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · have := d4_inj (add_left_cancel h2)
      subst this
      rfl
    · exfalso
      apply hd j k hj hk
      have : a + (d4 j + d4 k) = a + 0 := by rw [← add_assoc, h2, ← h1, add_zero]
      exact add_left_cancel this
  have fE_surj : Function.Surjective fE := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | h a b =>
      have hab : GridAdj a.1 b.1 := (SimpleGraph.mem_edgeSet _).1 hz
      obtain ⟨k, hk⟩ := (gridAdj_iff _ _).1 hab
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := edge_of_adj a.2 b.2 hk
      · exact ⟨⟨e, he⟩, Subtype.ext (Sym2.eq_iff.2 (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))⟩
      · exact ⟨⟨e, he⟩, Subtype.ext (Sym2.eq_iff.2 (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))⟩
  have fC_inj : Function.Injective fC := by
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, k⟩, hb⟩ h
    have h' : connT true (occU U) a j = connT true (occU U) b k := congrArg Subtype.val h
    have hm := near_mem_connT true (occU U) a j
    rw [h'] at hm
    obtain ⟨rfl, rfl⟩ := conn_eq_of_mem (mem_edgesOf.1 ha).2.1 (mem_edgesOf.1 hb).2.1
      (near_mem_connT true (occU U) a j) hm
    rfl
  have fC_surj : Function.Surjective fC := by
    rintro ⟨K, hK⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨⟨e, he⟩, rfl⟩
  let eE := Equiv.ofBijective fE ⟨fE_inj, fE_surj⟩
  let eC := Equiv.ofBijective fC ⟨fC_inj, fC_surj⟩
  refine ⟨φ, eE.symm.trans eC, fun e x y hxy => ?_⟩
  obtain ⟨e', rfl⟩ : ∃ e', eE e' = e := ⟨eE.symm e, eE.apply_symm_apply e⟩
  have hψ : (eE.symm.trans eC) (eE e') = fC e' := by simp [eC]; rfl
  rw [hψ]
  obtain ⟨⟨u, j⟩, he⟩ := e'
  have hJ := joins_edge true he
  have hxy' : s((⟨u, (mem_edgesOf.1 he).1⟩ : U), ⟨u + d4 j, (mem_edgesOf.1 he).2.2⟩) =
      s(x, y) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact ⟨hJ.2.1, hJ.2.2⟩
  · rw [← h1, ← h2]; exact ⟨hJ.2.2, hJ.2.1⟩

end Assembly
end UnilluminableRooms
