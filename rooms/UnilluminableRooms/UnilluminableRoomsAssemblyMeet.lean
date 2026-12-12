import UnilluminableRooms.UnilluminableRoomsAssemblyLocal

/-!
# Graphs of assemblies: modules, connectors and how they meet in the construction

* the pieces of the construction are modules and connectors in the sense of Definition 6.1
  (`isModuleAt_moduleT`, `isConnector_connT`);
* their lattice points (`inRoom_moduleT`, `inRoom_connT`): a module has the nine points of the
  square of side `2` around its source and its four tips; a connector has its centre and the
  four points adjacent to it;
* tiles of different pieces have different C-vertices, so the pieces are disjoint.
-/

namespace UnilluminableRooms
namespace Assembly

/-- The lattice points of a module at `4u`. -/
def ModPt (u x : Pt) : Prop :=
  (4 * u.1 - 1 ≤ x.1 ∧ x.1 ≤ 4 * u.1 + 1 ∧ 4 * u.2 - 1 ≤ x.2 ∧ x.2 ≤ 4 * u.2 + 1) ∨
  (x.2 = 4 * u.2 ∧ (x.1 = 4 * u.1 + 2 ∨ x.1 = 4 * u.1 - 2)) ∨
  (x.1 = 4 * u.1 ∧ (x.2 = 4 * u.2 + 2 ∨ x.2 = 4 * u.2 - 2))

/-- The lattice points of a connector at the C-point `c`. -/
def ConPt (c x : Pt) : Prop :=
  x = c ∨ (x.2 = c.2 ∧ (x.1 = c.1 + 1 ∨ x.1 = c.1 - 1)) ∨
    (x.1 = c.1 ∧ (x.2 = c.2 + 1 ∨ x.2 = c.2 - 1))

theorem box_cases {d : Pt} (h1 : -1 ≤ d.1) (h2 : d.1 ≤ 1) (h3 : -1 ≤ d.2) (h4 : d.2 ≤ 1) :
    d = 0 ∨ ∃ m, d = d8 m := by
  obtain ⟨a, b⟩ := d
  simp only at h1 h2 h3 h4
  interval_cases a <;> interval_cases b <;> first
    | (left; rfl) | (right; exact ⟨0, rfl⟩) | (right; exact ⟨1, rfl⟩) | (right; exact ⟨2, rfl⟩)
    | (right; exact ⟨3, rfl⟩) | (right; exact ⟨4, rfl⟩) | (right; exact ⟨5, rfl⟩)
    | (right; exact ⟨6, rfl⟩) | (right; exact ⟨7, rfl⟩)

theorem wingSec_cases (π : Bool) (occ : Pt → Bool) (u : Pt) (j : Fin 4) :
    wingSec π occ u j = j ∨ wingSec π occ u j = j + 3 := by
  unfold wingSec; split_ifs <;> simp

theorem thirdSec_cases (π : Bool) (occ : Pt → Bool) (u : Pt) (j b : Fin 4) :
    thirdSec π occ u j b = b ∨ thirdSec π occ u j b = b + 3 := by
  unfold thirdSec; split_ifs <;> simp

theorem conPt_of_secC {c x : Pt} (hc : (c.1 + c.2) % 2 = 1) (k : Fin 4)
    (h : x ∈ (secC c k).verts) : ConPt c x := by
  rw [mem_secC hc] at h
  obtain ⟨c1, c2⟩ := c
  obtain ⟨x1, x2⟩ := x
  unfold ConPt
  fin_cases k <;> simp [d4] at h ⊢ <;> omega

theorem inRoom_moduleT (π : Bool) (occ : Pt → Bool) (u x : Pt) :
    InRoom (moduleT π occ u) x ↔ ModPt u x := by
  unfold InRoom moduleT
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ⟨m, rfl⟩ | ⟨j, rfl⟩, hx⟩
    · rw [mem_secP (sc4_even u)] at hx
      obtain ⟨u1, u2⟩ := u
      obtain ⟨x1, x2⟩ := x
      unfold ModPt
      fin_cases m <;> simp [sc, d8] at hx ⊢ <;> omega
    · rw [mem_secC (core_odd u j)] at hx
      obtain ⟨u1, u2⟩ := u
      obtain ⟨x1, x2⟩ := x
      unfold ModPt
      rcases wingSec_cases π occ (u1, u2) j with h | h <;> rw [h] at hx <;>
        fin_cases j <;> simp [sc, d4] at hx ⊢ <;> omega
  · intro h
    obtain ⟨u1, u2⟩ := u
    obtain ⟨x1, x2⟩ := x
    unfold ModPt at h
    simp only at h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · rcases box_cases (d := (x1 - 4 * u1, x2 - 4 * u2)) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) with hd | ⟨m, hd⟩
      · refine ⟨secP (sc 4 (u1, u2)) 0, Or.inl ⟨0, rfl⟩, ?_⟩
        rw [mem_secP (sc4_even _)]; left
        simp [Prod.ext_iff, sc] at hd ⊢; omega
      · refine ⟨secP (sc 4 (u1, u2)) m, Or.inl ⟨m, rfl⟩, ?_⟩
        rw [mem_secP (sc4_even _)]; right; left
        rw [← hd]; simp [sc]
    · refine ⟨_, Or.inr ⟨0, rfl⟩, ?_⟩
      rw [mem_secC (core_odd _ _)]
      rcases wingSec_cases π occ (u1, u2) 0 with h | h <;> rw [h] <;> simp [sc, d4] <;> omega
    · refine ⟨_, Or.inr ⟨2, rfl⟩, ?_⟩
      rw [mem_secC (core_odd _ _)]
      rcases wingSec_cases π occ (u1, u2) 2 with h | h <;> rw [h] <;> simp [sc, d4] <;> omega
    · refine ⟨_, Or.inr ⟨1, rfl⟩, ?_⟩
      rw [mem_secC (core_odd _ _)]
      rcases wingSec_cases π occ (u1, u2) 1 with h | h <;> rw [h] <;> simp [sc, d4] <;> omega
    · refine ⟨_, Or.inr ⟨3, rfl⟩, ?_⟩
      rw [mem_secC (core_odd _ _)]
      rcases wingSec_cases π occ (u1, u2) 3 with h | h <;> rw [h] <;> simp [sc, d4] <;> omega

theorem cenT_odd (π : Bool) (u : Pt) {j : Fin 4} (hj : j = 0 ∨ j = 1) :
    ((cenT π u j).1 + (cenT π u j).2) % 2 = 1 :=
  conn_odd u (edgeSide_idx π u hj)

theorem inRoom_connT (π : Bool) (occ : Pt → Bool) (u : Pt) {j : Fin 4} (hj : j = 0 ∨ j = 1)
    (x : Pt) : InRoom (connT π occ u j) x ↔ ConPt (cenT π u j) x := by
  have hc := cenT_odd π u hj
  unfold InRoom connT
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases ht with rfl | rfl | rfl <;> exact conPt_of_secC hc _ hx
  · intro h
    set c := cenT π u j
    set b := edgeSide π u j
    -- the neighbours of `c` are `c + d4 m`
    have hnb : x = c ∨ ∃ m, x = c + d4 m := by
      obtain ⟨c1, c2⟩ := c
      obtain ⟨x1, x2⟩ := x
      unfold ConPt at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
      · left; rfl
      · right; exact ⟨0, by simp [d4, h]⟩
      · right; exact ⟨2, by simp [d4, h]; omega⟩
      · right; exact ⟨1, by simp [d4, h]⟩
      · right; exact ⟨3, by simp [d4, h]; omega⟩
    rcases hnb with rfl | ⟨m, rfl⟩
    · exact ⟨_, Or.inl rfl, (mem_secC hc _ _).2 (Or.inl rfl)⟩
    · -- `m` is one of `b, b + 1, b + 2, b + 3`
      have key : ∀ m b' : Fin 4, m = b' ∨ m = b' + 1 ∨ m = b' + 2 ∨ m = b' + 3 := by decide
      have hm := key m b
      rcases hm with rfl | rfl | rfl | rfl
      · rcases thirdSec_cases π occ u j b with h3 | h3
        · refine ⟨_, Or.inr (Or.inr rfl), (mem_secC hc _ _).2 ?_⟩
          rw [h3]; right; left; rfl
        · refine ⟨_, Or.inr (Or.inr rfl), (mem_secC hc _ _).2 ?_⟩
          rw [h3]; right; right; rw [show ∀ b' : Fin 4, b' + 3 + 1 = b' by decide]
      · exact ⟨_, Or.inl rfl, (mem_secC hc _ _).2 (Or.inr (Or.inl rfl))⟩
      · exact ⟨_, Or.inl rfl, (mem_secC hc _ _).2 (Or.inr (Or.inr (by
          rw [add_assoc]; rfl)))⟩
      · exact ⟨_, Or.inr (Or.inl rfl), (mem_secC hc _ _).2 (Or.inr (Or.inr (by
          rw [add_assoc]; rfl)))⟩

end Assembly
end UnilluminableRooms
