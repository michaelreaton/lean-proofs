import UnilluminableRooms.UnilluminableRoomsAssemblyContact
import UnilluminableRooms.UnilluminableRoomsAssemblyLocal
import UnilluminableRooms.UnilluminableRoomsAssemblyRoom

/-!
# Graphs of assemblies: grid steps, ownership, chains of tiles

Lemmas used by the sufficiency proof (`UnilluminableRoomsAssemblySufficiency`):

* `gridAdj_iff`: grid neighbours differ by a unit vector `d4 k`;
* `edge_of_adj`: a grid edge of `U` is an element of `edgesOf U`, in one orientation;
* `cen_close`: two connectors of the construction that meet belong to the same grid edge or
  lie in the same face, on opposite edges of a unit square;
* `mod_close`: two modules that meet sit at grid neighbours;
* `fan_chain`, `wing_adj`, `trel_symm`: chains of edge-sharing tiles inside a module.
-/

namespace UnilluminableRooms
namespace Assembly

/-! ### Grid steps -/

theorem gridAdj_iff (a b : Pt) : GridAdj a b ↔ ∃ k, b = a + d4 k := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold GridAdj
  constructor
  · intro h
    simp only at h
    have : (b1 = a1 + 1 ∧ b2 = a2) ∨ (b1 = a1 ∧ b2 = a2 + 1) ∨ (b1 = a1 - 1 ∧ b2 = a2) ∨
        (b1 = a1 ∧ b2 = a2 - 1) := by
      rcases abs_cases (a1 - b1) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
        rcases abs_cases (a2 - b2) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> rw [h3, h4] at h <;> omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp [d4]⟩
    · exact ⟨1, by simp [d4]⟩
    · exact ⟨2, by simp [d4, sub_eq_add_neg]⟩
    · exact ⟨3, by simp [d4, sub_eq_add_neg]⟩
  · rintro ⟨k, h⟩
    rw [Prod.ext_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    fin_cases k <;> simp [d4]

theorem mem_edgesOf {U : Finset Pt} {e : Pt × Fin 4} :
    e ∈ edgesOf U ↔ e.1 ∈ U ∧ (e.2 = 0 ∨ e.2 = 1) ∧ e.1 + d4 e.2 ∈ U := by
  simp [edgesOf, and_assoc]

theorem edge_of_adj {U : Finset Pt} {a b : Pt} (ha : a ∈ U) (hb : b ∈ U) {k : Fin 4}
    (hk : b = a + d4 k) :
    ∃ e ∈ edgesOf U, (e.1 = a ∧ e.1 + d4 e.2 = b) ∨ (e.1 = b ∧ e.1 + d4 e.2 = a) := by
  subst hk
  fin_cases k
  · exact ⟨(a, 0), mem_edgesOf.2 ⟨ha, Or.inl rfl, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(a, 1), mem_edgesOf.2 ⟨ha, Or.inr rfl, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
  · have h : a + d4 2 + d4 0 = a := by obtain ⟨x, y⟩ := a; simp [d4]
    exact ⟨(a + d4 2, 0), mem_edgesOf.2 ⟨hb, Or.inl rfl, by simp only; rw [h]; exact ha⟩,
      Or.inr ⟨rfl, h⟩⟩
  · have h : a + d4 3 + d4 1 = a := by obtain ⟨x, y⟩ := a; simp [d4]
    exact ⟨(a + d4 3, 1), mem_edgesOf.2 ⟨hb, Or.inr rfl, by simp only; rw [h]; exact ha⟩,
      Or.inr ⟨rfl, h⟩⟩

theorem sc4_inj {u u' : Pt} (h : sc 4 u = sc 4 u') : u = u' := by
  obtain ⟨x, y⟩ := u
  obtain ⟨a, b⟩ := u'
  simp only [sc, Prod.mk.injEq] at h ⊢
  omega

theorem sc4_ne (u : Pt) (k : Fin 4) : sc 4 u ≠ sc 4 (u + d4 k) := by
  intro h
  have h2 : u + d4 k = u + 0 := by rw [add_zero]; exact (sc4_inj h).symm
  exact d4_ne_zero k (add_left_cancel h2)

theorem gOf_sc (u : Pt) : gOf (sc 4 u) = u := by
  obtain ⟨x, y⟩ := u
  simp only [gOf, sc, Prod.mk.injEq]
  omega

/-! ### Modules and connectors that meet -/

theorem mod_close {u u' x : Pt} (h1 : ModPt u x) (h2 : ModPt u' x) (hne : u ≠ u') :
    ∃ k, u' = u + d4 k := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨z1, z2⟩ := x
  simp only [ModPt] at h1 h2
  have : (a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b) ∨
      (a' = a ∧ b' = b - 1) ∨ (a' = a ∧ b' = b) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by simp [d4]⟩
  · exact ⟨1, by simp [d4]⟩
  · exact ⟨2, by simp [d4, sub_eq_add_neg]⟩
  · exact ⟨3, by simp [d4, sub_eq_add_neg]⟩
  · exact absurd rfl hne

theorem cen_close_00 (π : Bool) (u u' x : Pt) (h1 : ConPt (cenT π u 0) x)
    (h2 : ConPt (cenT π u' 0) x) :
    (u' = u ∧ (0 : Fin 4) = 0) ∨
      ((0 : Fin 4) = 0 ∧ (u' = u + d4 (0 + 1) ∨ u = u' + d4 (0 + 1))) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨z1, z2⟩ := x
  cases π <;> by_cases p1 : (a + b) % 2 = 0 <;> by_cases p2 : (a' + b') % 2 = 0 <;>
    simp [ConPt, cenT, edgeSide, eps, p1, p2, sc, d4, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem cen_close_01 (π : Bool) (u u' x : Pt) (h1 : ConPt (cenT π u 0) x)
    (h2 : ConPt (cenT π u' 1) x) :
    (u' = u ∧ (1 : Fin 4) = 0) ∨
      ((1 : Fin 4) = 0 ∧ (u' = u + d4 (0 + 1) ∨ u = u' + d4 (0 + 1))) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨z1, z2⟩ := x
  cases π <;> by_cases p1 : (a + b) % 2 = 0 <;> by_cases p2 : (a' + b') % 2 = 0 <;>
    simp [ConPt, cenT, edgeSide, eps, p1, p2, sc, d4, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem cen_close_10 (π : Bool) (u u' x : Pt) (h1 : ConPt (cenT π u 1) x)
    (h2 : ConPt (cenT π u' 0) x) :
    (u' = u ∧ (0 : Fin 4) = 1) ∨
      ((0 : Fin 4) = 1 ∧ (u' = u + d4 (1 + 1) ∨ u = u' + d4 (1 + 1))) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨z1, z2⟩ := x
  cases π <;> by_cases p1 : (a + b) % 2 = 0 <;> by_cases p2 : (a' + b') % 2 = 0 <;>
    simp [ConPt, cenT, edgeSide, eps, p1, p2, sc, d4, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem cen_close_11 (π : Bool) (u u' x : Pt) (h1 : ConPt (cenT π u 1) x)
    (h2 : ConPt (cenT π u' 1) x) :
    (u' = u ∧ (1 : Fin 4) = 1) ∨
      ((1 : Fin 4) = 1 ∧ (u' = u + d4 (1 + 1) ∨ u = u' + d4 (1 + 1))) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨z1, z2⟩ := x
  cases π <;> by_cases p1 : (a + b) % 2 = 0 <;> by_cases p2 : (a' + b') % 2 = 0 <;>
    simp [ConPt, cenT, edgeSide, eps, p1, p2, sc, d4, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem cen_close (π : Bool) (u u' : Pt) {j j' : Fin 4} (hj : j = 0 ∨ j = 1)
    (hj' : j' = 0 ∨ j' = 1) (x : Pt) (h1 : ConPt (cenT π u j) x) (h2 : ConPt (cenT π u' j') x) :
    (u' = u ∧ j' = j) ∨ (j' = j ∧ (u' = u + d4 (j + 1) ∨ u = u' + d4 (j + 1))) := by
  rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact cen_close_00 π u u' x h1 h2
  · exact cen_close_01 π u u' x h1 h2
  · exact cen_close_10 π u u' x h1 h2
  · exact cen_close_11 π u u' x h1 h2

theorem not_square_edges {U : Finset Pt} (hU : SquareFree U) {u : Pt} {j : Fin 4}
    (hj : j = 0 ∨ j = 1) (h1 : (u, j) ∈ edgesOf U) (h2 : (u + d4 (j + 1), j) ∈ edgesOf U) :
    False := by
  rw [mem_edgesOf] at h1 h2
  obtain ⟨x, y⟩ := u
  rcases hj with rfl | rfl
  · have := hU (x, y)
    simp [d4] at h1 h2 this
    tauto
  · have := hU (x - 1, y)
    simp [d4, sub_eq_add_neg] at h1 h2 this
    tauto

/-! ### Ownership -/

theorem moduleT_disj {π : Bool} {occ : Pt → Bool} {u u' : Pt} (h : u ≠ u') :
    Disjoint (moduleT π occ u) (moduleT π occ u') := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨j, hj⟩ := owner_of_moduleT h1
  obtain ⟨j', hj'⟩ := owner_of_moduleT h2
  rw [hj] at hj'
  injection hj' with e1 e2
  exact h e1

theorem module_conn_disj {π : Bool} {occ : Pt → Bool} {u u' : Pt} {j : Fin 4}
    (hj : j = 0 ∨ j = 1) : Disjoint (moduleT π occ u) (connT π occ u' j) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨k, hk⟩ := owner_of_moduleT h1
  rw [owner_of_connT hj h2] at hk
  cases hk

theorem conn_eq_of_mem {π : Bool} {occ : Pt → Bool} {u u' : Pt} {j j' : Fin 4}
    (hj : j = 0 ∨ j = 1) (hj' : j' = 0 ∨ j' = 1) {t : Tile} (h1 : t ∈ connT π occ u j)
    (h2 : t ∈ connT π occ u' j') : u = u' ∧ j = j' := by
  have e := owner_of_connT hj h1
  rw [owner_of_connT hj' h2] at e
  injection e with e1 e2
  exact ⟨e1.symm, e2.symm⟩

theorem near_mem_connT (π : Bool) (occ : Pt → Bool) (u : Pt) (j : Fin 4) :
    secC (cenT π u j) (edgeSide π u j + 1) ∈ connT π occ u j := by
  unfold connT; exact Finset.mem_insert_self _ _

/-! ### Chains of tiles -/

/-- Chains of edge-sharing tiles of `R`. -/
abbrev TRel (R : Finset Tile) : Tile → Tile → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ TileAdj a b)

theorem tileAdj_symm {t u : Tile} (h : TileAdj t u) : TileAdj u t := by
  obtain ⟨hne, p, q, hpq, h1, h2, h3, h4⟩ := h
  exact ⟨Ne.symm hne, p, q, hpq, h3, h4, h1, h2⟩

theorem trel_symm {R : Finset Tile} {a b : Tile} (h : TRel R a b) : TRel R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, tileAdj_symm hbc.2.2⟩ ih

theorem trel_step {R : Finset Tile} {a b : Tile} (ha : a ∈ R) (hb : b ∈ R) (h : TileAdj a b) :
    TRel R a b := Relation.ReflTransGen.single ⟨ha, hb, h⟩

theorem conn_chain {R K : Finset Tile} (hKR : K ⊆ R) (hK : IsConnector K) {t t' : Tile}
    (ht : t ∈ K) (ht' : t' ∈ K) : TRel R t t' := by
  obtain ⟨c, -, t1, t2, t3, -, -, -, h12, h23, -, hmem⟩ := hK
  have m1 : t1 ∈ K := (hmem t1).2 (Or.inl rfl)
  have m2 : t2 ∈ K := (hmem t2).2 (Or.inr (Or.inl rfl))
  have m3 : t3 ∈ K := (hmem t3).2 (Or.inr (Or.inr rfl))
  have s12 : TRel R t1 t2 := trel_step (hKR m1) (hKR m2) h12
  have s23 : TRel R t2 t3 := trel_step (hKR m2) (hKR m3) h23
  have from1 : ∀ t ∈ K, TRel R t1 t := by
    intro t ht
    rcases (hmem t).1 ht with rfl | rfl | rfl
    exacts [.refl, s12, s12.trans s23]
  exact (trel_symm (from1 t ht)).trans (from1 t' ht')

theorem secP_adj {p : Pt} (hp : (p.1 + p.2) % 2 = 0) (k : Fin 8) :
    TileAdj (secP p k) (secP p (k + 1)) :=
  ⟨fun h => (by decide : ∀ k : Fin 8, k ≠ k + 1) k (secP_inj p h), p, p + d8 (k + 1),
    fun h => d8_ne_zero (k + 1) (by
      have h2 : p + d8 (k + 1) = p + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h2),
    (mem_secP hp _ _).2 (Or.inl rfl), (mem_secP hp _ _).2 (Or.inr (Or.inr rfl)),
    (mem_secP hp _ _).2 (Or.inl rfl), (mem_secP hp _ _).2 (Or.inr (Or.inl rfl))⟩

theorem fan_chain {R : Finset Tile} {p : Pt} (hp : (p.1 + p.2) % 2 = 0)
    (hR : ∀ k, secP p k ∈ R) (m : Fin 8) : TRel R (secP p 0) (secP p m) := by
  have key : ∀ n (hn : n < 8), TRel R (secP p 0) (secP p ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact .refl
    | succ n ih =>
      intro hn
      have e : (⟨n + 1, hn⟩ : Fin 8) = ⟨n, by omega⟩ + 1 := by
        ext; simp [Fin.val_add]; omega
      rw [e]; exact (ih (by omega)).tail ⟨hR _, hR _, secP_adj hp _⟩
  exact key m.val m.isLt

theorem wing_no_src (π : Bool) (occ : Pt → Bool) (u : Pt) (k : Fin 4) :
    sc 4 u ∉ (secC (sc 4 u + d4 k) (wingSec π occ u k)).verts := by
  rw [mem_secC (core_odd u k)]
  rcases wingSec_cases π occ u k with hw | hw <;> rw [hw] <;> obtain ⟨x, y⟩ := u <;>
    fin_cases k <;> simp [sc, d4, Prod.ext_iff] <;> omega

theorem wing_adj (π : Bool) (occ : Pt → Bool) (u : Pt) (k : Fin 4) :
    ∃ m, TileAdj (secP (sc 4 u) m) (secC (sc 4 u + d4 k) (wingSec π occ u k)) := by
  have hs := wing_no_src π occ u k
  have hP := mem_secP (sc4_even u)
  rcases wingSec_cases π occ u k with hw | hw <;> rw [hw] at hs ⊢ <;>
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
  · refine ⟨0, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 0, sc 4 u + d8 1,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨2, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 1, sc 4 u + d8 3,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨4, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 2, sc 4 u + d8 5,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨6, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 3, sc 4 u + d8 7,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨7, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 0, sc 4 u + d8 7,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨1, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 1, sc 4 u + d8 1,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨3, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 2, sc 4 u + d8 3,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]
  · refine ⟨5, fun h => hs (h ▸ (hP _ _).2 (Or.inl rfl)), sc 4 u + d4 3, sc 4 u + d8 5,
      ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [mem_secP (sc4_even _)]) <;>
      (try rw [mem_secC (core_odd _ _)]) <;> obtain ⟨x, y⟩ := u <;>
      simp [d8, d4, sc, Prod.ext_iff]

end Assembly
end UnilluminableRooms
