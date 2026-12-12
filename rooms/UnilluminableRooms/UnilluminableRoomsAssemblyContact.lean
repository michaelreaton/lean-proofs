import UnilluminableRooms.UnilluminableRoomsAssemblyMeet

/-!
# Graphs of assemblies: the pieces of the construction and condition (i)

* `isModuleAt_moduleT`, `isConnector_connT`: the pieces are modules and connectors.
* `owner_of_moduleT`, `owner_of_connT`: tiles of different pieces have different C-vertices.
* `contact_left`, `contact_right`, `modules_meet_exactly`, `conn_meets_only`: the connector of
  a grid edge meets the modules of its two ends in one tile edge each, the two edges having the
  edge midpoint `q` in common, the two modules meet exactly in `q`, and the connector meets no
  other module.
-/

namespace UnilluminableRooms
namespace Assembly

theorem cNbr_eq (s : Pt) (k : Fin 4) : cNbr s k = s + d4 k := by
  obtain ⟨x, y⟩ := s
  fin_cases k <;> simp [cNbr, d4, sub_eq_add_neg]

theorem secC_adj {c : Pt} (hc : (c.1 + c.2) % 2 = 1) (k : Fin 4) :
    TileAdj (secC c k) (secC c (k + 1)) := by
  refine ⟨fun h => (by decide : ∀ k : Fin 4, k ≠ k + 1) k (secC_inj c h), c, c + d4 (k + 1), ?_,
    (mem_secC hc _ _).2 (Or.inl rfl), (mem_secC hc _ _).2 (Or.inr (Or.inr rfl)),
    (mem_secC hc _ _).2 (Or.inl rfl), (mem_secC hc _ _).2 (Or.inr (Or.inl rfl))⟩
  intro h
  apply d4_ne_zero (k + 1)
  have := congrArg (· - c) h
  simp at this
  exact this.symm

theorem isModuleAt_moduleT (π : Bool) (occ : Pt → Bool) (u : Pt) :
    IsModuleAt (sc 4 u) (moduleT π occ u) := by
  refine ⟨by rw [isA_iff]; simp only [sc]; omega, fun k => secC (sc 4 u + d4 k) (wingSec π occ u k),
    fun k => ⟨?_, ?_⟩, fun t => ?_⟩
  · rw [cNbr_eq, mem_secC (core_odd u k)]; left; rfl
  · rw [mem_secC (core_odd u k)]
    have hne : ∀ m : Fin 4, sc 4 u ≠ sc 4 u + d4 k + d4 m ↔ m ≠ k + 2 := by
      intro m
      rw [add_assoc, ne_eq, ne_eq, ← sub_eq_zero (a := sc 4 u),
        show sc 4 u - (sc 4 u + (d4 k + d4 m)) = -(d4 k + d4 m) by abel, neg_eq_zero]
      constructor
      · intro h hm; apply h; rw [hm, d4_add_two]; abel
      · intro h hsum; apply h
        have : d4 m = d4 (k + 2) := by rw [d4_add_two]; exact eq_neg_of_add_eq_zero_right hsum
        exact d4_inj this
    have h0 : sc 4 u ≠ sc 4 u + d4 k := by
      intro h; apply d4_ne_zero k
      have := congrArg (· - sc 4 u) h; simp at this; exact this.symm
    have g : ∀ k : Fin 4, k ≠ k + 2 ∧ k + 3 ≠ k + 2 ∧ k + 1 ≠ k + 2 ∧ k + 3 + 1 ≠ k + 2 := by
      decide
    rintro (h | h | h)
    · exact h0 h
    · exact (hne (wingSec π occ u k)).2 (by
        rcases wingSec_cases π occ u k with hw | hw <;> rw [hw]
        exacts [(g k).1, (g k).2.1]) h
    · exact (hne (wingSec π occ u k + 1)).2 (by
        rcases wingSec_cases π occ u k with hw | hw <;> rw [hw]
        exacts [(g k).2.2.1, (g k).2.2.2]) h
  · unfold moduleT
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rw [mem_verts_P (sc4_even u)]
    constructor
    · rintro (⟨m, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨m, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨j, rfl⟩

theorem isConnector_connT (π : Bool) (occ : Pt → Bool) (u : Pt) {j : Fin 4}
    (hj : j = 0 ∨ j = 1) : IsConnector (connT π occ u j) := by
  have hc := cenT_odd π u hj
  set c := cenT π u j
  set b := edgeSide π u j
  refine ⟨c, (isC_iff c).2 hc, ?_⟩
  have f1 : ∀ b' : Fin 4, b' + 1 + 1 = b' + 2 := by decide
  have f2 : ∀ b' : Fin 4, b' + 2 + 1 = b' + 3 := by decide
  have f3 : ∀ b' : Fin 4, b' + 2 ≠ b' := by decide
  have f4 : ∀ b' : Fin 4, b' + 3 ≠ b' + 1 := by decide
  unfold connT
  rcases thirdSec_cases π occ u j b with h3 | h3 <;> rw [h3]
  · refine ⟨secC c b, secC c (b + 1), secC c (b + 2), (mem_secC hc _ _).2 (Or.inl rfl),
      (mem_secC hc _ _).2 (Or.inl rfl), (mem_secC hc _ _).2 (Or.inl rfl), secC_adj hc b, ?_,
      fun h => f3 b (secC_inj c h).symm, fun t => ?_⟩
    · have := secC_adj hc (b + 1); rwa [f1] at this
    · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨secC c (b + 1), secC c (b + 2), secC c (b + 3), (mem_secC hc _ _).2 (Or.inl rfl),
      (mem_secC hc _ _).2 (Or.inl rfl), (mem_secC hc _ _).2 (Or.inl rfl), ?_, ?_,
      fun h => f4 b (secC_inj c h).symm, fun t => ?_⟩
    · have := secC_adj hc (b + 1); rwa [f1] at this
    · have := secC_adj hc (b + 2); rwa [f2] at this
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Iff.rfl

theorem owner_of_moduleT {π : Bool} {occ : Pt → Bool} {u : Pt} {t : Tile}
    (ht : t ∈ moduleT π occ u) : ∃ j, owner (cv t) = .core u j := by
  unfold moduleT at ht
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
  rcases ht with ⟨m, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨j, hj, -⟩ := secP0_info m
    have h1 : secP (sc 4 u) m = shT (secP 0 m) (sc 4 u) := by rw [← secP_add]; simp
    rw [h1, cv_sh _ (sc4_even u), hj, add_comm]
    exact ⟨j, owner_core u j⟩
  · rw [cv_secC (core_odd u j)]; exact ⟨j, owner_core u j⟩

theorem owner_of_connT {π : Bool} {occ : Pt → Bool} {u : Pt} {j : Fin 4} (hj : j = 0 ∨ j = 1)
    {t : Tile} (ht : t ∈ connT π occ u j) : owner (cv t) = .conn u j (edgeSide π u j) := by
  unfold connT at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
  · rw [cv_secC (cenT_odd π u hj), cenT, owner_conn u (edgeSide_idx π u hj)]

theorem eps_adj (π : Bool) (u : Pt) (j : Fin 4) : eps π (u + d4 j) = !eps π u := by
  obtain ⟨x, y⟩ := u
  unfold eps
  have key : ((x, y) + d4 j).1 + ((x, y) + d4 j).2 = x + y + 1 ∨
      ((x, y) + d4 j).1 + ((x, y) + d4 j).2 = x + y - 1 := by
    fin_cases j <;> simp [d4] <;> omega
  by_cases h : (x + y) % 2 = 0
  · have h' : ¬ (((x, y) + d4 j).1 + ((x, y) + d4 j).2) % 2 = 0 := by omega
    simp only [h, h', decide_true, decide_false]; cases π <;> rfl
  · have h' : (((x, y) + d4 j).1 + ((x, y) + d4 j).2) % 2 = 0 := by omega
    simp only [h, h', decide_true, decide_false]; cases π <;> rfl

theorem add_d4_back (u : Pt) (j : Fin 4) : u + d4 j + d4 (j + 2) = u := by
  rw [d4_add_two]; abel

/-! ### The contact of a connector with the modules at its ends -/

section Contact

variable (π : Bool) (occ : Pt → Bool) (u : Pt) {j : Fin 4} (hj : j = 0 ∨ j = 1)
  (hu : occ u = true) (hv : occ (u + d4 j) = true)
include hj hu hv

/-- The midpoint of the grid edge. -/
abbrev qOf (u : Pt) (j : Fin 4) : Pt := sc 4 u + sc 2 (d4 j)

theorem contact_left :
    MeetsInEdge (connT π occ u j) (moduleT π occ u) (qOf u j) (cenT π u j + d4 (j + 2)) := by
  have hc := cenT_odd π u hj
  have hw : wingSec π occ u j = if eps π u then j else j + 3 := by
    unfold wingSec; rw [hv]; cases eps π u <;> rfl
  obtain ⟨x, y⟩ := u
  refine ⟨?_, fun z => ?_, ?_, ?_⟩
  · rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
      simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
  · rw [inRoom_connT π occ _ hj, inRoom_moduleT]
    obtain ⟨z1, z2⟩ := z
    rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
      simp [ConPt, ModPt, qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff] <;> omega
  · -- the near tile of the connector at the left end
    unfold connT
    rcases hj with rfl | rfl <;> cases he : eps π (x, y)
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_self _ _, ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_self _ _, ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
  · -- the wing of the left module along the edge
    refine ⟨secC (sc 4 (x, y) + d4 j) (wingSec π occ (x, y) j), ?_, ?_, ?_⟩
    · unfold moduleT
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    all_goals
      rw [mem_secC (core_odd _ j)]
      rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
        simp [hw, he, qOf, cenT, edgeSide, sc, d4, Prod.ext_iff] <;> omega

theorem contact_right :
    MeetsInEdge (connT π occ u j) (moduleT π occ (u + d4 j)) (qOf u j) (cenT π u j + d4 j) := by
  have hc := cenT_odd π u hj
  have hback : occ (u + d4 j + d4 (j + 2)) = true := by rw [add_d4_back]; exact hu
  have heps := eps_adj π u j
  have hw : wingSec π occ (u + d4 j) (j + 2) = if eps π u then j + 1 else j + 2 := by
    unfold wingSec; rw [hback, heps]
    have : ∀ j : Fin 4, j + 2 + 3 = j + 1 := by decide
    cases eps π u <;> simp [this]
  obtain ⟨x, y⟩ := u
  refine ⟨?_, fun z => ?_, ?_, ?_⟩
  · rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
      simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
  · rw [inRoom_connT π occ _ hj, inRoom_moduleT]
    obtain ⟨z1, z2⟩ := z
    rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
      simp [ConPt, ModPt, qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff] <;> omega
  · unfold connT
    rcases hj with rfl | rfl <;> cases he : eps π (x, y)
    · refine ⟨_, Finset.mem_insert_self _ _, ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_self _ _, ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩ <;>
        rw [mem_secC hc] <;> simp [qOf, cenT, edgeSide, he, sc, d4, Prod.ext_iff]
  · refine ⟨secC (sc 4 ((x, y) + d4 j) + d4 (j + 2)) (wingSec π occ ((x, y) + d4 j) (j + 2)),
      ?_, ?_, ?_⟩
    · unfold moduleT
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j + 2, Finset.mem_univ _, rfl⟩)
    all_goals
      rw [mem_secC (core_odd _ _), hw]
      rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
        simp [he, qOf, cenT, edgeSide, sc, d4, Prod.ext_iff] <;> omega

theorem modules_meet_exactly :
    MeetsExactlyIn (moduleT π occ u) (moduleT π occ (u + d4 j)) (qOf u j) := by
  intro z
  rw [inRoom_moduleT, inRoom_moduleT]
  obtain ⟨x, y⟩ := u
  obtain ⟨z1, z2⟩ := z
  rcases hj with rfl | rfl <;> simp [ModPt, qOf, sc, d4, Prod.ext_iff] <;> omega

theorem conn_meets_only (u' : Pt) (h : Meets (connT π occ u j) (moduleT π occ u')) :
    u' = u ∨ u' = u + d4 j := by
  obtain ⟨z, h1, h2⟩ := h
  rw [inRoom_connT π occ _ hj] at h1
  rw [inRoom_moduleT] at h2
  obtain ⟨x, y⟩ := u
  obtain ⟨a, b⟩ := u'
  obtain ⟨z1, z2⟩ := z
  rcases hj with rfl | rfl <;> cases he : eps π (x, y) <;>
    simp [ConPt, ModPt, cenT, edgeSide, he, sc, d4, Prod.ext_iff] at h1 h2 ⊢ <;> omega

end Contact

end Assembly
end UnilluminableRooms
