import UnilluminableRooms.UnilluminableRoomsAssemblyConstruction

/-!
# Graphs of assemblies: membership in the construction is local

* `mem_build`: a tile lies in `build π U` iff `memTest` accepts it.
* `memTest_shift`: translating a tile by `4g` translates the grid by `g` (and flips the
  parity class when `g` is odd).
* `memTest_local`: `memTest` only reads `occ u` for `4u` within distance `3` of the C-vertex.
-/

namespace UnilluminableRooms
namespace Assembly

theorem sc4_even (u : Pt) : ((sc 4 u).1 + (sc 4 u).2) % 2 = 0 := by
  simp only [sc]; omega

theorem d4_add_two' (c : Pt) (j : Fin 4) : c + d4 (j + 2) = c - d4 j := by
  rw [d4_add_two, sub_eq_add_neg]

theorem core_odd (u : Pt) (j : Fin 4) : ((sc 4 u + d4 j).1 + (sc 4 u + d4 j).2) % 2 = 1 := by
  obtain ⟨x, y⟩ := u
  fin_cases j <;> simp [sc, d4] <;> omega

theorem conn_odd (u : Pt) {j b : Fin 4} (h : IsConnIdx j b) :
    ((sc 4 u + sc 2 (d4 j) + d4 b).1 + (sc 4 u + sc 2 (d4 j) + d4 b).2) % 2 = 1 := by
  obtain ⟨x, y⟩ := u
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [sc, d4] <;> omega

theorem edgeSide_idx (π : Bool) (u : Pt) {j : Fin 4} (hj : j = 0 ∨ j = 1) :
    IsConnIdx j (edgeSide π u j) := by
  unfold edgeSide
  rcases hj with rfl | rfl <;> cases eps π u <;> decide

theorem secP0_info : ∀ m : Fin 8, ∃ j : Fin 4,
    cv (secP 0 m) = d4 j ∧ (sk (secP 0 m) = j + 1 ∨ sk (secP 0 m) = j + 2) := by decide

/-- The tiles at the core C-point `4u + d4 j` in the sectors `j + 1`, `j + 2` contain `4u`. -/
theorem src_mem_core (u : Pt) (j : Fin 4) {k : Fin 4} (hk : k = j + 1 ∨ k = j + 2) :
    sc 4 u ∈ (secC (sc 4 u + d4 j) k).verts := by
  rw [mem_secC (core_odd u j)]
  right
  rcases hk with rfl | rfl
  · right; rw [show j + 1 + 1 = j + 2 by rw [add_assoc]; rfl, d4_add_two']; simp
  · left; rw [d4_add_two']; simp

theorem mem_build (π : Bool) (U : Finset Pt) (t : Tile) :
    t ∈ build π U ↔ memTest π (fun x => decide (x ∈ U)) t = true := by
  set occ : Pt → Bool := fun x => decide (x ∈ U) with hocc
  unfold build
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨u, hu, ht⟩ | ⟨⟨u, j⟩, he, ht⟩)
    · unfold moduleT at ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨m, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨j, hj, hk⟩ := secP0_info m
        have h1 : secP (sc 4 u) m = shT (secP 0 m) (sc 4 u) := by
          rw [← secP_add]; simp
        unfold memTest memCK
        rw [h1, cv_sh _ (sc4_even u), sk_sh _ (sc4_even u), hj, add_comm, owner_core]
        simp only [coreTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨by simpa [hocc] using hu, ?_⟩
        rcases hk with h | h <;> simp [h]
      · unfold memTest memCK
        rw [cv_secC (core_odd u j), sk_secC (core_odd u j), owner_core]
        simp [coreTest, hocc, hu]
    · simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton] at he
      obtain ⟨⟨hu, hj⟩, hv⟩ := he
      have hidx := edgeSide_idx π u hj
      unfold connT at ht
      unfold memTest memCK
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;>
      · rw [cenT, cv_secC (conn_odd u hidx), sk_secC (conn_odd u hidx), owner_conn u hidx]
        simp [connTest, hocc, hu, hv]
  · intro h
    unfold memTest memCK at h
    rcases ho : owner (cv t) with ⟨u, j⟩ | ⟨u, j, b⟩ | _ <;> rw [ho] at h
    · simp only [coreTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨hu, hk⟩ := h
      have hu' : u ∈ U := by simpa [hocc] using hu
      have hc := owner_core_iff.1 ho
      left
      refine ⟨u, hu', ?_⟩
      unfold moduleT
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rw [← secC_cv t, hc]
      rcases hk with (hk | hk) | hk
      · left; exact (mem_verts_P (sc4_even u) _).1 (src_mem_core u j (Or.inl hk)) |>.imp
          fun _ h => h.symm
      · left; exact (mem_verts_P (sc4_even u) _).1 (src_mem_core u j (Or.inr hk)) |>.imp
          fun _ h => h.symm
      · right; exact ⟨j, by rw [hk]⟩
    · simp only [connTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hu, hv⟩, hb⟩, hk⟩ := h
      obtain ⟨hidx, hc⟩ := owner_conn_iff.1 ho
      right
      have hj : j = 0 ∨ j = 1 := by rcases hidx with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      refine ⟨(u, j), ?_, ?_⟩
      · simp only [edgesOf, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨⟨by simpa [hocc] using hu, hj⟩, by simpa [hocc] using hv⟩
      · unfold connT
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [← secC_cv t, hc, cenT, hb]
        rcases hk with (hk | hk) | hk <;> rw [hk]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · simp at h

/-! ### Translation -/

/-- The parity class after translating the grid by `g`. -/
def piSh (π : Bool) (g : Pt) : Bool := if (g.1 + g.2) % 2 = 0 then π else !π

theorem eps_add (π : Bool) (u g : Pt) : eps π (u + g) = eps (piSh π g) u := by
  unfold eps piSh
  obtain ⟨x, y⟩ := u
  obtain ⟨a, b⟩ := g
  simp only [Prod.mk_add_mk]
  by_cases h : (a + b) % 2 = 0
  · simp only [h, ↓reduceIte]
    have : ((x + a + (y + b)) % 2 = 0) ↔ ((x + y) % 2 = 0) := by omega
    simp only [this]
  · simp only [h, ↓reduceIte]
    have : ((x + a + (y + b)) % 2 = 0) ↔ ¬ ((x + y) % 2 = 0) := by omega
    simp only [this]
    cases π <;> by_cases h' : (x + y) % 2 = 0 <;> simp [h']

theorem sc_add (n : ℤ) (u g : Pt) : sc n (u + g) = sc n u + sc n g := by
  simp [sc, mul_add]

theorem owner_add (c g : Pt) : owner (c + sc 4 g) =
    match owner c with
    | .core u j => .core (u + g) j
    | .conn u j b => .conn (u + g) j b
    | .none => .none := by
  rcases ho : owner c with ⟨u, j⟩ | ⟨u, j, b⟩ | _
  · rw [owner_core_iff.1 ho, add_right_comm, ← sc_add, owner_core]
  · obtain ⟨hidx, rfl⟩ := owner_conn_iff.1 ho
    rw [show sc 4 u + sc 2 (d4 j) + d4 b + sc 4 g = sc 4 (u + g) + sc 2 (d4 j) + d4 b by
      rw [sc_add]; abel, owner_conn _ hidx]
  · rcases ho' : owner (c + sc 4 g) with ⟨u, j⟩ | ⟨u, j, b⟩ | _
    · exfalso
      have := owner_core_iff.1 ho'
      have hc : c = sc 4 (u - g) + d4 j := by
        rw [show u = (u - g) + g by abel, sc_add] at this
        rw [show c = c + sc 4 g - sc 4 g by abel, this]; abel
      rw [hc, owner_core] at ho; exact absurd ho (by simp)
    · exfalso
      obtain ⟨hidx, h⟩ := owner_conn_iff.1 ho'
      have hc : c = sc 4 (u - g) + sc 2 (d4 j) + d4 b := by
        rw [show u = (u - g) + g by abel, sc_add] at h
        rw [show c = c + sc 4 g - sc 4 g by abel, h]; abel
      rw [hc, owner_conn _ hidx] at ho; exact absurd ho (by simp)
    · rfl

theorem memTest_shift (π : Bool) (occ : Pt → Bool) (t : Tile) (g : Pt) :
    memTest π occ (shT t (sc 4 g)) = memTest (piSh π g) (fun u => occ (u + g)) t := by
  unfold memTest memCK
  rw [cv_sh _ (sc4_even g), sk_sh _ (sc4_even g), owner_add]
  rcases owner (cv t) with ⟨u, j⟩ | ⟨u, j, b⟩ | _
  · simp only [coreTest, wingSec, eps_add, add_right_comm u g]
  · simp only [connTest, thirdSec, wIsU, edgeSide, eps_add, add_right_comm u g,
      add_right_comm (u + d4 j) g]
    rfl
  · rfl

/-! ### Locality -/

/-- `4v` lies within distance `3` of `c` in each coordinate. -/
def Win (c v : Pt) : Prop :=
  c.1 - 3 ≤ 4 * v.1 ∧ 4 * v.1 ≤ c.1 + 3 ∧ c.2 - 3 ≤ 4 * v.2 ∧ 4 * v.2 ≤ c.2 + 3

theorem core_win (u : Pt) (j : Fin 4) :
    Win (sc 4 u + d4 j) u ∧ Win (sc 4 u + d4 j) (u + d4 j) := by
  obtain ⟨x, y⟩ := u
  fin_cases j <;> simp [Win, sc, d4] <;> omega

theorem conn_win (u : Pt) {j b : Fin 4} (h : IsConnIdx j b) :
    Win (sc 4 u + sc 2 (d4 j) + d4 b) u ∧ Win (sc 4 u + sc 2 (d4 j) + d4 b) (u + d4 j) ∧
    Win (sc 4 u + sc 2 (d4 j) + d4 b) (u + d4 b) ∧
    Win (sc 4 u + sc 2 (d4 j) + d4 b) (u + d4 j + d4 b) := by
  obtain ⟨x, y⟩ := u
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [Win, sc, d4] <;> omega

theorem memTest_local (π : Bool) {occ occ' : Pt → Bool} (t : Tile)
    (h : ∀ u : Pt, Win (cv t) u → occ u = occ' u) :
    memTest π occ t = memTest π occ' t := by
  unfold memTest memCK
  rcases ho : owner (cv t) with ⟨u, j⟩ | ⟨u, j, b⟩ | _
  · have hc := owner_core_iff.1 ho
    rw [hc] at h
    obtain ⟨w1, w2⟩ := core_win u j
    simp only [coreTest, wingSec]
    simp only [h u w1, h _ w2]
  · obtain ⟨hidx, hc⟩ := owner_conn_iff.1 ho
    rw [hc] at h
    obtain ⟨w1, w2, w3, w4⟩ := conn_win u hidx
    simp only [connTest, thirdSec, wIsU]
    simp only [h u w1, h _ w2, h _ w3, h _ w4]
    rfl
  · rfl

end Assembly
end UnilluminableRooms
