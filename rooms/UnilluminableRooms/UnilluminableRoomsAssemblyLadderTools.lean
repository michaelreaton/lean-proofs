import UnilluminableRooms.UnilluminableRoomsAssemblyNecessity

/-!
# Graphs of assemblies: tools for the `2 × 3` grid

General facts about an arbitrary assembly used in `UnilluminableRoomsAssemblyLadder`:

* `verts_close`, `cpt_unique`, `mem_of_three`: vertices of one tile are within distance one in
  each coordinate, a tile has one C-vertex, and three distinct vertices are all its vertices;
* `conn_centre`: the three tiles of a connector share a C-vertex, its centre;
* `no_cnbr_in_conn`: no tile of a connector has the C-point next to a source as a vertex (the
  module there already owns three of the four tiles at that C-point);
* `meets_only_pair`: a connector joining two modules meets no other module;
* `adj_diff`: adjacent vertices of a graph of an assembly have sources `4e` apart.
-/

namespace UnilluminableRooms
namespace Assembly

theorem verts_close {t : Tile} {x y : Pt} (hx : x ∈ t.verts) (hy : y ∈ t.verts) :
    x.1 - y.1 ≤ 1 ∧ y.1 - x.1 ≤ 1 ∧ x.2 - y.2 ≤ 1 ∧ y.2 - x.2 ≤ 1 := by
  rw [mem_verts_iff'] at hx hy
  obtain ⟨i, j, u⟩ := t
  simp only [MemLin] at hx hy
  omega

theorem cpt_unique {t : Tile} {a b : Pt} (ha : (a.1 + a.2) % 2 = 1) (hb : (b.1 + b.2) % 2 = 1)
    (hat : a ∈ t.verts) (hbt : b ∈ t.verts) : a = b := by
  obtain ⟨m, rfl⟩ := (mem_verts_C ha t).1 hat
  rw [mem_secC ha] at hbt
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  simp only at ha hb
  rcases hbt with h | h | h
  · exact h.symm
  · exfalso; fin_cases m <;> simp [d4, Prod.ext_iff] at h <;> omega
  · exfalso; fin_cases m <;> simp [d4, Prod.ext_iff] at h <;> omega

theorem mem_of_three {t : Tile} {a b c x : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) (hc : c ∈ t.verts) (hx : x ∈ t.verts) :
    x = a ∨ x = b ∨ x = c := by
  by_contra h
  simp only [not_or] at h
  have hsub : ({x, a, b, c} : Finset Pt) ⊆ t.verts := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({x, a, b, c} : Finset Pt).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2]),
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h3 : t.verts.card ≤ 3 := by
    unfold Tile.verts; split_ifs <;> exact Finset.card_le_three
  have := Finset.card_le_card hsub
  omega

theorem four_in_three {α : Type*} [DecidableEq α] {a b c x₁ x₂ x₃ x₄ : α}
    (h₁ : x₁ = a ∨ x₁ = b ∨ x₁ = c) (h₂ : x₂ = a ∨ x₂ = b ∨ x₂ = c)
    (h₃ : x₃ = a ∨ x₃ = b ∨ x₃ = c) (h₄ : x₄ = a ∨ x₄ = b ∨ x₄ = c)
    (n12 : x₁ ≠ x₂) (n13 : x₁ ≠ x₃) (n14 : x₁ ≠ x₄) (n23 : x₂ ≠ x₃) (n24 : x₂ ≠ x₄)
    (n34 : x₃ ≠ x₄) : False := by
  have hsub : ({x₁, x₂, x₃, x₄} : Finset α) ⊆ {a, b, c} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({x₁, x₂, x₃, x₄} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34]
  have := Finset.card_le_card hsub
  have h3 := Finset.card_le_three (a := a) (b := b) (c := c)
  omega

/-- The three tiles of a connector share a C-vertex. -/
theorem conn_centre {K : Finset Tile} (hK : IsConnector K) :
    ∃ c : Pt, (c.1 + c.2) % 2 = 1 ∧ (∀ t ∈ K, c ∈ t.verts) ∧ ∃ t₁ t₂ t₃ : Tile,
      t₁ ∈ K ∧ t₂ ∈ K ∧ t₃ ∈ K ∧ t₁ ≠ t₂ ∧ t₂ ≠ t₃ ∧ t₁ ≠ t₃ ∧
      ∀ t ∈ K, t = t₁ ∨ t = t₂ ∨ t = t₃ := by
  obtain ⟨c, hc, t₁, t₂, t₃, h1, h2, h3, a12, a23, n13, hmem⟩ := hK
  refine ⟨c, (isC_iff c).1 hc, fun t ht => ?_, t₁, t₂, t₃, (hmem _).2 (Or.inl rfl),
    (hmem _).2 (Or.inr (Or.inl rfl)), (hmem _).2 (Or.inr (Or.inr rfl)), a12.1, a23.1, n13,
    fun t ht => (hmem t).1 ht⟩
  rcases (hmem t).1 ht with rfl | rfl | rfl <;> assumption

/-- Every C-vertex of a tile of a connector is the centre. -/
theorem conn_cv {K : Finset Tile} (hK : IsConnector K) :
    ∃ c : Pt, (c.1 + c.2) % 2 = 1 ∧ ∀ t ∈ K, cv t = c := by
  obtain ⟨c, hc, hall, -⟩ := conn_centre hK
  exact ⟨c, hc, fun t ht => cpt_unique (cv_odd t) hc (cv_mem t) (hall t ht)⟩

section

variable {R : Finset Tile} {S : Finset Pt} {M : Pt → Finset Tile} {C : Finset (Finset Tile)}

theorem six_in_four : ∀ k mw m₁ m₂ m₃ : Fin 4, ¬ (mw ≠ k + 2 ∧ mw ≠ k + 1 ∧ m₁ ≠ m₂ ∧
    m₂ ≠ m₃ ∧ m₁ ≠ m₃ ∧ m₁ ≠ k + 1 ∧ m₁ ≠ k + 2 ∧ m₁ ≠ mw ∧ m₂ ≠ k + 1 ∧ m₂ ≠ k + 2 ∧
    m₂ ≠ mw ∧ m₃ ≠ k + 1 ∧ m₃ ≠ k + 2 ∧ m₃ ≠ mw) := by decide

/-- No tile of a connector has, as a vertex, a C-point next to a source. -/
theorem no_cnbr_in_conn (hA : IsAssembly R S M C) {s : Pt} (hs : s ∈ S) {K : Finset Tile}
    (hK : K ∈ C) {T : Tile} (hT : T ∈ K) (k : Fin 4) : s + d4 k ∉ T.verts := by
  intro hT'
  obtain ⟨hAs, w, hw, hM⟩ := hA.module s hs
  have hs0 : (s.1 + s.2) % 2 = 0 := by rw [isA_iff] at hAs; omega
  have ha : ((s + d4 k).1 + (s + d4 k).2) % 2 = 1 := by
    obtain ⟨x, y⟩ := s; fin_cases k <;> simp [d4] at hs0 ⊢ <;> omega
  obtain ⟨c, hc, hall, t₁, t₂, t₃, m1, m2, m3, n12, n23, n13, -⟩ :=
    conn_centre (hA.connector K hK)
  have hca : c = s + d4 k := cpt_unique hc ha (hall T hT) hT'
  subst hca
  have hback : s + d4 k + d4 (k + 2) = s := add_d4_back s k
  -- the tiles of `M s` at `s + d4 k`
  have hin1 : secC (s + d4 k) (k + 1) ∈ M s := (hM _).2 (Or.inl ((mem_secC ha _ _).2
    (Or.inr (Or.inr (by rw [show k + 1 + 1 = k + 2 from
      (by decide : ∀ k : Fin 4, k + 1 + 1 = k + 2) k, hback])))))
  have hin2 : secC (s + d4 k) (k + 2) ∈ M s :=
    (hM _).2 (Or.inl ((mem_secC ha _ _).2 (Or.inr (Or.inl hback.symm))))
  have hwk : s + d4 k ∈ (w k).verts := by rw [← cNbr_eq]; exact (hw k).1
  obtain ⟨mw, hmw⟩ := (mem_verts_C ha _).1 hwk
  have hns := (hw k).2
  rw [hmw, mem_secC ha] at hns
  have mw1 : mw ≠ k + 2 := fun h => hns (Or.inr (Or.inl (by rw [h, hback])))
  have mw2 : mw ≠ k + 1 := fun h => hns (Or.inr (Or.inr (by
    rw [h, show k + 1 + 1 = k + 2 from (by decide : ∀ k : Fin 4, k + 1 + 1 = k + 2) k,
      hback])))
  have hin3 : secC (s + d4 k) mw ∈ M s := by rw [← hmw]; exact (hM _).2 (Or.inr ⟨k, rfl⟩)
  have hdisj := Finset.disjoint_left.1 (hA.disj_mk s hs K hK)
  obtain ⟨n₁, rfl⟩ := (mem_verts_C ha t₁).1 (hall _ m1)
  obtain ⟨n₂, rfl⟩ := (mem_verts_C ha t₂).1 (hall _ m2)
  obtain ⟨n₃, rfl⟩ := (mem_verts_C ha t₃).1 (hall _ m3)
  have nm : ∀ {n n' : Fin 4}, secC (s + d4 k) n ∈ M s → secC (s + d4 k) n' ∈ K → n' ≠ n :=
    fun h h' e => hdisj (e ▸ h) h'
  exact six_in_four k mw n₁ n₂ n₃ ⟨mw1, mw2, fun e => n12 (by rw [e]),
    fun e => n23 (by rw [e]), fun e => n13 (by rw [e]), nm hin1 m1, nm hin2 m1,
    nm hin3 m1, nm hin1 m2, nm hin2 m2, nm hin3 m2, nm hin1 m3, nm hin2 m3, nm hin3 m3⟩

/-- A connector joining the modules at `a` and `b` meets no other module. -/
theorem meets_only_pair (hA : IsAssembly R S M C) {K : Finset Tile} (hK : K ∈ C) {a b : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hJ : Joins M K a b) {u : Pt} (hu : u ∈ S)
    (hm : Meets K (M u)) : u = a ∨ u = b := by
  obtain ⟨s₁, -, s₂, -, -, -, honly⟩ := contact_diff hA hK
  have h1 := honly a ha hJ.2.1
  have h2 := honly b hb hJ.2.2
  have h3 := honly u hu hm
  have hab := hJ.1
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact absurd rfl hab

end

/-- Adjacent vertices of a graph of an assembly have sources `4e` apart. -/
theorem adj_diff {V : Type*} {G : SimpleGraph V} {R : Finset Tile} {S : Finset Pt}
    {M : Pt → Finset Tile} {C : Finset (Finset Tile)} (hA : IsAssembly R S M C) (φ : V ≃ S)
    (ψ : G.edgeSet ≃ C)
    (hφψ : ∀ (e : G.edgeSet) (x y : V), e.1 = s(x, y) →
      Meets (ψ e).1 (M (φ x)) ∧ Meets (ψ e).1 (M (φ y)))
    {x y : V} (hxy : G.Adj x y) : ∃ k, (φ y).1 = (φ x).1 + sc 4 (d4 k) := by
  obtain ⟨hmx, hmy⟩ := hφψ ⟨s(x, y), (SimpleGraph.mem_edgeSet _).2 hxy⟩ x y rfl
  have hne : (φ x).1 ≠ (φ y).1 := fun h => hxy.ne (φ.injective (Subtype.ext h))
  exact joins_diff hA (ψ _).2 (φ x).2 (φ y).2 ⟨hne, hmx, hmy⟩

end Assembly
end UnilluminableRooms
