import Pentagulation.PentagulationStripSew

/-!
# Connectivity of a three-edge join

After two deletions at least one joining edge survives. A side with at most
one deletion is connected even with its socket removed. When both deletions
are on the same side, the intact side connects all surviving neighbors of
the socket on the affected side.
-/

namespace Pentagulation.Strip

open Function

theorem color_eq_of_connected {V : Type} (G : SimpleGraph V) (h : G.Connected)
    (c : V → Prop) (hc : ∀ x y, G.Adj x y → (c x ↔ c y)) (x y : V) : c x ↔ c y := by
  obtain ⟨p⟩ := h.preconnected x y
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hc _ _ h).trans ih

theorem connected_of_colors {V : Type} (G : SimpleGraph V) (base : V)
    (h : ∀ c : V → Prop, (∀ x y, G.Adj x y → (c x ↔ c y)) → ∀ x, c base ↔ c x) :
    G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨base, fun x => (h (G.Reachable base) ?_ x).mp SimpleGraph.Reachable.rfl⟩
  intro x y hxy
  exact ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩

namespace Socket

variable {V D W E : Type} {R : Ribbon V D} {T : Ribbon W E}
variable (s : Socket R) (t : Socket T) (pair : Equiv.Perm (Fin 3))

theorem adj_left {x y : s.LiveVertex} (h : R.graph.Adj x.val y.val) :
    (s.sew t pair).graph.Adj (.inl x) (.inl y) := by
  obtain ⟨d, hx, hy⟩ := h
  have hn : R.tail (R.rev d) ≠ s.vertex := hy ▸ y.property
  refine ⟨.inl ⟨d, hx ▸ x.property⟩, congrArg Sum.inl (Subtype.ext hx), ?_⟩
  change Sum.map s.tail t.tail
    ((s.cut ⟨d, hx ▸ x.property⟩).elim Sum.inl (fun i => .inr (t.mate (pair i)))) = _
  rw [s.cut_live _ hn]
  exact congrArg Sum.inl (Subtype.ext hy)

theorem adj_right {x y : t.LiveVertex} (h : T.graph.Adj x.val y.val) :
    (s.sew t pair).graph.Adj (.inr x) (.inr y) := by
  obtain ⟨d, hx, hy⟩ := h
  have hn : T.tail (T.rev d) ≠ t.vertex := hy ▸ y.property
  refine ⟨.inr ⟨d, hx ▸ x.property⟩, congrArg Sum.inr (Subtype.ext hx), ?_⟩
  change Sum.map s.tail t.tail
    ((t.cut ⟨d, hx ▸ x.property⟩).elim Sum.inr (fun i => .inl (s.mate (pair.symm i)))) = _
  rw [t.cut_live _ hn]
  exact congrArg Sum.inr (Subtype.ext hy)

theorem adj_cross (i : Fin 3) :
    (s.sew t pair).graph.Adj (.inl (s.tail (s.mate i))) (.inr (t.tail (t.mate (pair i)))) := by
  refine ⟨.inl (s.mate i), rfl, ?_⟩
  change Sum.map s.tail t.tail
    ((s.cut (s.mate i)).elim Sum.inl (fun i => .inr (t.mate (pair i)))) = _
  rw [s.cut_mate]
  rfl

private theorem vertex_adj_iff (x : V) :
    R.graph.Adj s.vertex x ↔ ∃ i, (s.tail (s.mate i)).val = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨i, rfl⟩ := s.complete d hd
    exact ⟨i, hx⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s.port i, s.port_tail i, rfl⟩

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem card_live : Fintype.card s.LiveVertex = Fintype.card V - 1 := by
  exact (Fintype.card_subtype_compl (· = s.vertex)).trans (by rw [Fintype.card_subtype_eq])

private def lifted (u : Finset s.LiveVertex) : Finset V :=
  u.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem lifted_alive (u : Finset s.LiveVertex) (x : s.LiveVertex) :
    x.val ∉ s.lifted u ↔ x ∉ u := by simp [lifted]

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem socket_alive (u : Finset s.LiveVertex) :
    s.vertex ∉ s.lifted u := by
  simp only [lifted, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  exact fun x _ => x.property

private theorem colors_without_socket (hR : Robust R.graph)
    (u : Finset s.LiveVertex) (hu : u.card ≤ 1)
    (c : (x : s.LiveVertex) → x ∉ u → Prop)
    (hc : ∀ x y hx hy, R.graph.Adj x.val y.val → (c x hx ↔ c y hy))
    (a b : s.LiveVertex) (ha : a ∉ u) (hb : b ∉ u) : c a ha ↔ c b hb := by
  let removed := insert s.vertex (s.lifted u)
  have hcard : removed.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simpa [lifted] using Nat.succ_le_succ hu)
  have good (x : {x : V // x ∉ removed}) : x.val ≠ s.vertex := by
    intro he
    exact x.property (by simp [removed, he])
  have live (x : {x : V // x ∉ removed}) : (⟨x.val, good x⟩ : s.LiveVertex) ∉ u :=
    (s.lifted_alive u _).mp (fun m => x.property (Finset.mem_insert_of_mem m))
  let c' (x : {x : V // x ∉ removed}) := c ⟨x.val, good x⟩ (live x)
  have ha' : a.val ∉ removed := by simpa [removed, a.property] using ha
  have hb' : b.val ∉ removed := by simpa [removed, b.property] using hb
  exact color_eq_of_connected _ (hR.2 _ hcard) c'
    (fun x y he => hc ⟨x.val, good x⟩ ⟨y.val, good y⟩ (live x) (live y) he)
    ⟨a.val, ha'⟩ ⟨b.val, hb'⟩

private theorem colors_through_socket (hR : Robust R.graph)
    (u : Finset s.LiveVertex) (hu : u.card ≤ 2)
    (c : (x : s.LiveVertex) → x ∉ u → Prop)
    (hc : ∀ x y hx hy, R.graph.Adj x.val y.val → (c x hx ↔ c y hy))
    (P : Prop) (hp : ∀ i (hi : s.tail (s.mate i) ∉ u), c _ hi ↔ P)
    (x : s.LiveVertex) (hx : x ∉ u) : c x hx ↔ P := by
  let removed := s.lifted u
  let c' (x : {x : V // x ∉ removed}) :=
    if h : x.val = s.vertex then P else c ⟨x.val, h⟩ ((s.lifted_alive u _).mp x.property)
  have he (x y : {x : V // x ∉ removed}) (h : R.graph.Adj x.val y.val) : c' x ↔ c' y := by
    dsimp only [c']
    split <;> split
    · rename_i hx hy
      exact (R.graph.ne_of_adj h (hx.trans hy.symm)).elim
    · rename_i hx hy
      obtain ⟨i, hi⟩ := (s.vertex_adj_iff y.val).mp (hx ▸ h)
      have hm : s.tail (s.mate i) = (⟨y.val, hy⟩ : s.LiveVertex) := Subtype.ext hi
      have h' := hp i (hm.symm ▸ (s.lifted_alive u _).mp y.property)
      simpa only [hm] using h'.symm
    · rename_i hx hy
      obtain ⟨i, hi⟩ := (s.vertex_adj_iff x.val).mp (hy ▸ h.symm)
      have hm : s.tail (s.mate i) = (⟨x.val, hx⟩ : s.LiveVertex) := Subtype.ext hi
      exact (by
        have h' := hp i (hm.symm ▸ (s.lifted_alive u _).mp x.property)
        simpa only [hm] using h')
    · exact hc _ _ _ _ h
  have hcard : removed.card ≤ 2 := by simpa [removed, lifted] using hu
  have hconst := color_eq_of_connected _ (hR.2 _ hcard) c' he
    ⟨x.val, (s.lifted_alive u x).mpr hx⟩ ⟨s.vertex, s.socket_alive u⟩
  simpa only [c', dite_eq_right x.property, dite_eq_left rfl] using hconst

omit [Fintype V] [Fintype W] in
private theorem cross_alive (u : Finset (s.LiveVertex ⊕ t.LiveVertex)) (hu : u.card ≤ 2) :
    ∃ i, Sum.inl (s.tail (s.mate i)) ∉ u ∧ Sum.inr (t.tail (t.mate (pair i))) ∉ u := by
  by_contra! h
  let f (i : Fin 3) : u :=
    if hi : Sum.inl (s.tail (s.mate i)) ∈ u then ⟨.inl _, hi⟩ else ⟨.inr _, h i hi⟩
  have hf : Injective f := by
    intro i j eq
    have he := congrArg Subtype.val eq
    dsimp only [f] at he
    split at he <;> split at he
    · exact s.mate_tail_inj (Sum.inl.inj he)
    · contradiction
    · contradiction
    · exact pair.injective (t.mate_tail_inj (Sum.inr.inj he))
  have hc := Fintype.card_le_of_injective f hf
  simp at hc
  omega

/-- A three-edge join of two three-connected pieces is three-connected. -/
theorem sew_robust (hR : Robust R.graph) (hT : Robust T.graph) :
    Robust (s.sew t pair).graph := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_sum, s.card_live, t.card_live]
    have := hR.1
    have := hT.1
    omega
  intro u hu
  obtain ⟨i, hai, hbi⟩ := s.cross_alive t pair u hu
  let a := s.tail (s.mate i)
  let b := t.tail (t.mate (pair i))
  apply connected_of_colors _ ⟨.inl a, hai⟩
  intro c hc
  let l (x : s.LiveVertex) (hx : x ∉ u.toLeft) := c ⟨.inl x, by simpa using hx⟩
  let r (x : t.LiveVertex) (hx : x ∉ u.toRight) := c ⟨.inr x, by simpa using hx⟩
  have hl x y hx hy (h : R.graph.Adj x.val y.val) : l x hx ↔ l y hy :=
    hc _ _ (s.adj_left t pair h)
  have hr x y hx hy (h : T.graph.Adj x.val y.val) : r x hx ↔ r y hy :=
    hc _ _ (s.adj_right t pair h)
  have ex (j : Fin 3) (hj : s.tail (s.mate j) ∉ u.toLeft)
      (hk : t.tail (t.mate (pair j)) ∉ u.toRight) : l _ hj ↔ r _ hk :=
    hc _ _ (s.adj_cross t pair j)
  have ha : a ∉ u.toLeft := by simpa using hai
  have hb : b ∉ u.toRight := by simpa using hbi
  have ab : l a ha ↔ r b hb := ex i ha hb
  have hcount := u.card_toLeft_add_card_toRight
  have lconst (x : s.LiveVertex) (hx : x ∉ u.toLeft) : l x hx ↔ l a ha := by
    by_cases hleft : u.toLeft.card ≤ 1
    · exact s.colors_without_socket hR _ hleft l hl x a hx ha
    · have hright : u.toRight.card ≤ 1 := by omega
      have hempty : u.toRight = ∅ := Finset.card_eq_zero.mp (by omega)
      apply (s.colors_through_socket hR _ (by omega) l hl (r b hb) ?_ x hx).trans ab.symm
      intro j hj
      have hk : t.tail (t.mate (pair j)) ∉ u.toRight := by simp [hempty]
      exact (ex j hj hk).trans (t.colors_without_socket hT _ hright r hr _ b hk hb)
  have rconst (x : t.LiveVertex) (hx : x ∉ u.toRight) : r x hx ↔ r b hb := by
    by_cases hright : u.toRight.card ≤ 1
    · exact t.colors_without_socket hT _ hright r hr x b hx hb
    · have hleft : u.toLeft.card ≤ 1 := by omega
      have hempty : u.toLeft = ∅ := Finset.card_eq_zero.mp (by omega)
      apply (t.colors_through_socket hT _ (by omega) r hr (l a ha) ?_ x hx).trans ab
      intro j hj
      have hk : s.tail (s.mate (pair.symm j)) ∉ u.toLeft := by simp [hempty]
      have he := ex (pair.symm j) hk (by simpa using hj)
      exact (by simpa using he.symm : r _ hj ↔ l _ hk).trans
        (s.colors_without_socket hR _ hleft l hl _ a hk ha)
  rintro ⟨x | x, hx⟩
  · exact (lconst x (by simpa using hx)).symm
  · exact ab.trans (rconst x (by simpa using hx)).symm

end Socket

end Pentagulation.Strip
