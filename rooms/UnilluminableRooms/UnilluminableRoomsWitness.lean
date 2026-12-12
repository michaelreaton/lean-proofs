import UnilluminableRooms.UnilluminableRoomsNormal

/-!
# Unilluminable rooms: a ten-sided room on `T` with eleven posts and exactly two sources

The room is the union of the forty tiles `W`; its boundary is the sixteen-point cycle `cyc`
with ten corners; the posts are the eleven interior B- and C-points `PL`; the sources are
`(2, 2)` and `(4, 2)`.  Every fact is reduced to a finite Boolean check evaluated by the kernel.
-/

namespace UnilluminableRooms.Witness

open UnilluminableRooms

/-- The tiles of the room, each one sharing an edge with an earlier one. -/
def W : List Tile := [⟨0, 1, false⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 2, true⟩, ⟨1, 1, true⟩, ⟨1, 1, false⟩, ⟨1, 0, true⟩, ⟨1, 2, false⟩, ⟨1, 2, true⟩, ⟨1, 3, false⟩, ⟨2, 0, true⟩, ⟨2, 0, false⟩, ⟨2, -1, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩, ⟨2, 2, false⟩, ⟨2, 2, true⟩, ⟨2, 3, false⟩, ⟨2, 3, true⟩, ⟨2, 4, false⟩, ⟨3, -1, true⟩, ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩, ⟨3, 2, false⟩, ⟨3, 2, true⟩, ⟨3, 3, false⟩, ⟨3, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 0, true⟩, ⟨4, 1, false⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩, ⟨5, 1, true⟩, ⟨5, 1, false⟩, ⟨5, 2, false⟩, ⟨5, 2, true⟩]

/-- The room. -/
def R : Finset Tile := W.toFinset

/-- The boundary cycle. -/
def cyc : Fin 16 → Pt := ![(0, 1), (1, 1), (2, 0), (3, -1), (4, 0), (5, 1), (6, 1), (6, 2), (6, 3),
  (5, 3), (4, 4), (3, 5), (2, 4), (1, 3), (0, 3), (0, 2)]

/-- The posts. -/
def PL : List Pt := [(1, 2), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 3),
  (5, 2)]

/-- The post set. -/
def P : Finset Pt := PL.toFinset

/-- The vertices of a tile as a list. -/
def vertsL (t : Tile) : List Pt :=
  if (t.i + t.j) % 2 = 0 then
    (if t.upper then [(t.i, t.j), (t.i, t.j + 1), (t.i + 1, t.j + 1)]
     else [(t.i, t.j), (t.i + 1, t.j), (t.i + 1, t.j + 1)])
  else
    (if t.upper then [(t.i + 1, t.j), (t.i + 1, t.j + 1), (t.i, t.j + 1)]
     else [(t.i, t.j), (t.i + 1, t.j), (t.i, t.j + 1)])

theorem mem_vertsL (p : Pt) (t : Tile) : p ∈ t.verts ↔ p ∈ vertsL t := by
  unfold Tile.verts vertsL
  simp only [Int.even_iff]
  split_ifs <;> simp

theorem contains_vertsL (p : Pt) (t : Tile) : (vertsL t).contains p = true ↔ p ∈ t.verts := by
  rw [mem_vertsL, List.contains_iff_mem]

/-- Boolean A-point test. -/
def isA (p : Pt) : Bool := p.1 % 2 == 0 && p.2 % 2 == 0

theorem isA_iff (p : Pt) : isA p = true ↔ IsAPoint p := by
  simp [isA, IsAPoint, Int.even_iff]

/-- The cycle turns at `i`. -/
def turnB (i : Fin 16) : Bool := cyc (i + 1) - cyc i != cyc i - cyc (i - 1)

/-- `{p, q}` is an edge of the cycle. -/
def edgeB (p q : Pt) : Bool :=
  (List.finRange 16).any fun i => (cyc i == p && cyc (i + 1) == q) || (cyc i == q && cyc (i + 1) == p)

/-- Every tile at `p` is a tile of the room. -/
def interiorB (p : Pt) : Bool := (cand p).all fun t => !(vertsL t).contains p || W.contains t

/-- Two tiles share an edge. -/
def adjB (t u : Tile) : Bool :=
  t != u && (vertsL t).any fun p => (vertsL t).any fun q =>
    p != q && (vertsL u).contains p && (vertsL u).contains q

/-! ### The finite checks, evaluated by the kernel -/

theorem chk_inj : (List.finRange 16).all (fun i => (List.finRange 16).all fun j =>
    i == j || cyc i != cyc j) = true := by decide +kernel

theorem chk_cycle_edges : (List.finRange 16).all (fun i => cyc i != cyc (i + 1) &&
    (W.filter fun t => (vertsL t).contains (cyc i) && (vertsL t).contains (cyc (i + 1))).length
      == 1) = true := by decide +kernel

theorem chk_other_edges : W.all (fun t => (vertsL t).all fun p => (vertsL t).all fun q =>
    p == q || edgeB p q ||
      W.any fun t' => t' != t && (vertsL t').contains p && (vertsL t').contains q) = true := by
  decide +kernel

theorem chk_corners : W.all (fun t => (vertsL t).all fun p =>
    isA p || PL.contains p || (List.finRange 16).any fun i => cyc i == p && turnB i) = true := by
  decide +kernel

theorem chk_posts : PL.all (fun p => !isA p && interiorB p) = true := by decide +kernel

theorem chk_sources_only : W.all (fun t => (vertsL t).all fun p =>
    !isA p || !interiorB p || p == (2, 2) || p == (4, 2)) = true := by decide +kernel

theorem chk_sources : [((2 : ℤ), (2 : ℤ)), (4, 2)].all (fun p => isA p && interiorB p) = true := by
  decide +kernel

theorem chk_conn : (List.range 39).all (fun k => (List.range (k + 1)).any fun j =>
    adjB (W.getD j ⟨0, 0, false⟩) (W.getD (k + 1) ⟨0, 0, false⟩)) = true := by decide +kernel

theorem chk_turns : (Finset.univ.filter fun k : Fin 16 =>
    cyc (k + 1) - cyc k ≠ cyc k - cyc (k - 1)).card = 10 := by decide +kernel

theorem chk_posts_card : P.card = 11 := by decide +kernel

theorem chk_len : W.length = 40 := by decide +kernel

/-! ### The room, its posts, sources and sides -/

theorem mem_R (t : Tile) : t ∈ R ↔ t ∈ W := List.mem_toFinset

theorem mem_P (p : Pt) : p ∈ P ↔ p ∈ PL := List.mem_toFinset

theorem interiorB_iff (p : Pt) : interiorB p = true ↔ IsInteriorPt R p := by
  unfold interiorB IsInteriorPt
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have := h t (mem_cand_of_mem_verts ht)
    rw [(contains_vertsL p t).2 ht] at this
    simpa [mem_R] using this
  · intro h t _
    by_cases ht : p ∈ t.verts
    · have := (mem_R t).1 (h t ht)
      simp [this]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, contains_vertsL]
      exact Or.inl ht

/-- The witness cycle is the boundary cycle of the room. -/
theorem hc : IsBdryCycle R cyc where
  inj := by
    intro i j h
    have h1 := (List.all_eq_true.1 chk_inj) i (List.mem_finRange i)
    have h2 := (List.all_eq_true.1 h1) j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h h2
  bd := by
    intro p q
    constructor
    · rintro ⟨hne, t, ⟨ht, hp, hq⟩, hu⟩
      have h1 := (List.all_eq_true.1 chk_other_edges) t ((mem_R t).1 ht)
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
      · exact absurd (hu t' ⟨(mem_R t').2 ht', hp', hq'⟩) hne'
    · rintro ⟨i, h⟩
      have h1 := (List.all_eq_true.1 chk_cycle_edges) i (List.mem_finRange i)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
      obtain ⟨hne, hlen⟩ := h1
      obtain ⟨t0, ht0⟩ := List.length_eq_one_iff.1 hlen
      have key : ∀ t, (t ∈ R ∧ cyc i ∈ t.verts ∧ cyc (i + 1) ∈ t.verts) ↔ t = t0 := by
        intro t
        have hm : t ∈ W.filter (fun t => (vertsL t).contains (cyc i) &&
            (vertsL t).contains (cyc (i + 1))) ↔ t ∈ W ∧ ((vertsL t).contains (cyc i) &&
            (vertsL t).contains (cyc (i + 1))) = true := List.mem_filter
        rw [ht0, List.mem_singleton, Bool.and_eq_true, contains_vertsL, contains_vertsL] at hm
        rw [mem_R]
        exact hm.symm
      have hE : IsBdryEdge R (cyc i) (cyc (i + 1)) :=
        ⟨hne, t0, (key t0).2 rfl, fun t ht => (key t).1 ht⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE
      · exact hE.symm

theorem adjB_sound {t u : Tile} (h : adjB t u = true) : TileAdj t u := by
  unfold adjB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, contains_vertsL] at h
  obtain ⟨htu, p, hp, q, hq, ⟨hpq, hpu⟩, hqu⟩ := h
  exact ⟨htu, p, q, hpq, (mem_vertsL p t).2 hp, (mem_vertsL q t).2 hq, hpu, hqu⟩

theorem getD_mem {k : ℕ} (hk : k < 40) : W.getD k ⟨0, 0, false⟩ ∈ R := by
  rw [mem_R, List.getD_eq_getElem _ _ (by rw [chk_len]; exact hk)]
  exact List.getElem_mem _

theorem connected : TilesConnected R := by
  let r := fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b
  have reach : ∀ k, k < 40 →
      Relation.ReflTransGen r (W.getD 0 ⟨0, 0, false⟩) (W.getD k ⟨0, 0, false⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | k
      · exact Relation.ReflTransGen.refl
      · have h1 := (List.all_eq_true.1 chk_conn) k (List.mem_range.2 (by omega))
        obtain ⟨j, hj, hadj⟩ := List.any_eq_true.1 h1
        have hj' := List.mem_range.1 hj
        exact (ih j (by omega) (by omega)).tail ⟨getD_mem (by omega), getD_mem hk, adjB_sound hadj⟩
  have hsymm : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc', hne, p, q, hpq, h1, h2, h3, h4⟩ := hbc
      exact Relation.ReflTransGen.head ⟨hc', hb, fun h => hne h.symm, p, q, hpq, h3, h4, h1, h2⟩ ih
  have hidx : ∀ t ∈ R, ∃ k < 40, W.getD k ⟨0, 0, false⟩ = t := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ((mem_R t).1 ht)
    exact ⟨k, by rw [chk_len] at hk; exact hk, List.getD_eq_getElem _ _ hk⟩
  intro t ht u hu
  obtain ⟨a, ha, rfl⟩ := hidx t ht
  obtain ⟨b, hb, rfl⟩ := hidx u hu
  exact (hsymm _ _ (reach a ha)).trans (reach b hb)

theorem room : IsRoomOnT R :=
  ⟨⟨_, getD_mem (k := 0) (by omega)⟩, connected, ⟨13, cyc, hc.inj, hc.bd⟩⟩

theorem posts : IsPostSet R P := by
  refine ⟨fun p hp => ?_, fun p hA hin hnP => ?_⟩
  · have h := (List.all_eq_true.1 chk_posts) p ((mem_P p).1 hp)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun hA => ?_, (interiorB_iff p).1 h.2⟩
    rw [(isA_iff p).2 hA] at h
    exact Bool.noConfusion h.1
  · obtain ⟨t, ht, hpt⟩ := hin
    have h1 := (List.all_eq_true.1 chk_corners) t ((mem_R t).1 ht)
    have h := (List.all_eq_true.1 h1) p ((mem_vertsL p t).1 hpt)
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | ⟨i, hi, ht⟩
    · exact absurd ((isA_iff p).1 h) hA
    · exact absurd ((mem_P p).2 (List.contains_iff_mem.1 h)) hnP
    · rw [hc.corner_iff]
      refine ⟨i, hi.symm, ?_⟩
      unfold turnB at ht
      simpa using ht

theorem sources_eq : {s | IsSource R s} = {((2 : ℤ), (2 : ℤ)), (4, 2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA, hint⟩
    have hsum : (s.1 + s.2) % 2 = 0 := by obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ := hA; omega
    have ht0 : (⟨s.1, s.2, false⟩ : Tile) ∈ cand s := by simp [cand]
    have hs0 := mem_verts_of_cand hsum ht0
    have h := (List.all_eq_true.1 chk_sources_only) _ ((mem_R _).1 (hint _ hs0))
    have h' := (List.all_eq_true.1 h) s ((mem_vertsL _ _).1 hs0)
    rw [(isA_iff s).2 hA, (interiorB_iff s).2 hint] at h'
    simpa using h'
  · have h := List.all_eq_true.1 chk_sources
    rintro (rfl | rfl)
    · have h2 := h (2, 2) (by simp)
      rw [Bool.and_eq_true, isA_iff, interiorB_iff] at h2
      exact h2
    · have h2 := h (4, 2) (by simp)
      rw [Bool.and_eq_true, isA_iff, interiorB_iff] at h2
      exact h2

theorem sources_card : {s | IsSource R s}.encard = 2 := by
  rw [sources_eq]; exact Set.encard_pair (by decide)

theorem two_sources : ∃ s₁ s₂ : Pt, s₁ ≠ s₂ ∧ IsSource R s₁ ∧ IsSource R s₂ := by
  have h : ∀ s, s ∈ ({((2 : ℤ), (2 : ℤ)), (4, 2)} : Set Pt) → IsSource R s := by
    intro s hs; rw [← sources_eq] at hs; exact hs
  exact ⟨(2, 2), (4, 2), by decide, h _ (by simp), h _ (by simp)⟩

theorem sides : numSides R = 10 := by
  rw [hc.numSides_eq, chk_turns]; rfl

end UnilluminableRooms.Witness
