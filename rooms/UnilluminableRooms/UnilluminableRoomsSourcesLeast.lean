import UnilluminableRooms.UnilluminableRoomsSources
import UnilluminableRooms.UnilluminableRoomsSourcesSnake

/-!
# `12 n` is the least number of sides, for every `n ≥ 1`

§10, question 3 of arXiv:2611.13226v1: "Is 12n the least number [of sides of a hole-free lattice
room on T with n sources] for every n?"  Yes.  This is the side-count part of that question; the
same numbered question also asks which planar graphs occur as graphs of assemblies, which is not
treated here.  The paper proves the bound for `n = 1, 2, 3` and supplies the rooms with exactly
`12 n` sides; what is added here is the lower bound for every `n`.

* Lower bound, every `n`: `twelve_mul_le_of_mem_sideCountsSources` (`UnilluminableRoomsSources`).
* Attained: the pinwheel for `n = 1` (Theorem 3.1) and the straight snakes `Γₙ` for `n ≥ 2`
  (Proposition 6.4).  `Γ₂`, `Γ₃` and the pinwheel are checked by the kernel
  (`UnilluminableRoomsSourcesSnakeBase`); `Γₙ` for `n ≥ 4` is proved uniformly in `n`
  (`Snake.snake_room`).

The hypothesis `0 < n` is needed: with no sources the least number of sides is not `0`.
-/

namespace UnilluminableRooms

open Sources Snake

theorem encard_list (S : List Pt) (k : ℕ) (h : S.toFinset.card = k) :
    {s : Pt | s ∈ S}.encard = k := by
  have e : {s : Pt | s ∈ S} = ↑S.toFinset := by ext s; simp
  rw [e, Set.encard_coe_eq_coe_finsetCard, h]

/-- The pinwheel: one source, twelve sides. -/
theorem pinwheel : 12 ∈ sideCountsSources 1 := by
  have hc := Cert.cycle chk1
  refine ⟨W1.toFinset, ⟨⟨⟨0, 0, false⟩, by decide⟩, Cert.connected chk1_conn,
    ⟨9, _, hc.inj, hc.bd⟩⟩, Cert.corners chk1, ?_, ?_⟩
  · rw [Cert.sources chk1]; exact encard_list _ _ (by decide)
  · rw [hc.numSides_eq]
    have : (Finset.univ.filter fun k : Fin (9 + 3) => cycF cyc1L 9 (k + 1) - cycF cyc1L 9 k ≠
        cycF cyc1L 9 k - cycF cyc1L 9 (k - 1)).card = 12 := by decide +kernel
    rw [this]

/-- `Γ₂`: two sources, twenty-four sides. -/
theorem snake_two : 24 ∈ sideCountsSources 2 := by
  have hc := Cert.cycle chk2
  have hconn := connected_snake (n := 2) le_rfl
  have e : Rn 2 = W2.toFinset := by unfold Rn; rw [WL_two]
  rw [e] at hconn
  refine ⟨W2.toFinset, ⟨⟨⟨0, 0, false⟩, by decide⟩, hconn, ⟨22, _, hc.inj, hc.bd⟩⟩,
    Cert.corners chk2, ?_, ?_⟩
  · rw [Cert.sources chk2]; exact encard_list _ _ (by decide)
  · rw [hc.numSides_eq]
    have : (Finset.univ.filter fun k : Fin (22 + 3) => cycF cyc2L 22 (k + 1) - cycF cyc2L 22 k ≠
        cycF cyc2L 22 k - cycF cyc2L 22 (k - 1)).card = 24 := by decide +kernel
    rw [this]

/-- `Γ₃`: three sources, thirty-six sides. -/
theorem snake_three : 36 ∈ sideCountsSources 3 := by
  have hc := Cert.cycle chk3
  have hconn := connected_snake (n := 3) (by norm_num)
  have e : Rn 3 = W3.toFinset := by unfold Rn; rw [WL_three]
  rw [e] at hconn
  refine ⟨W3.toFinset, ⟨⟨⟨0, 0, false⟩, by decide⟩, hconn, ⟨35, _, hc.inj, hc.bd⟩⟩,
    Cert.corners chk3, ?_, ?_⟩
  · rw [Cert.sources chk3]; exact encard_list _ _ (by decide)
  · rw [hc.numSides_eq]
    have : (Finset.univ.filter fun k : Fin (35 + 3) => cycF cyc3L 35 (k + 1) - cycF cyc3L 35 k ≠
        cycF cyc3L 35 k - cycF cyc3L 35 (k - 1)).card = 36 := by decide +kernel
    rw [this]

/-- `12 n` is attained for every `n ≥ 1`. -/
theorem twelve_mul_mem_sideCountsSources {n : ℕ} (hn : 0 < n) : 12 * n ∈ sideCountsSources n := by
  match n, hn with
  | 1, _ => exact pinwheel
  | 2, _ => exact snake_two
  | 3, _ => exact snake_three
  | m + 4, _ =>
    obtain ⟨hR, hP, hs, hN⟩ := snake_room m
    exact ⟨Rn (m + 4), hR, hP, hs, hN⟩

/-- **Answer to the side-count part of §10, question 3.**  For every `n ≥ 1`, the least number of sides of a hole-free
lattice room on `T` with `n` sources is `12 n`. -/
theorem isLeast_sideCountsSources {n : ℕ} (hn : 0 < n) :
    IsLeast (sideCountsSources n) (12 * n) :=
  ⟨twelve_mul_mem_sideCountsSources hn, fun _ hN => twelve_mul_le_of_mem_sideCountsSources hN⟩

/-- The same in the paper's geometric terms. -/
theorem isLeast_geomSideCountsSources {n : ℕ} (hn : 0 < n) :
    IsLeast (geomSideCountsSources n) (12 * n) := by
  rw [geomSideCountsSources_eq]; exact isLeast_sideCountsSources hn

#print axioms Snake.snake_room
#print axioms isLeast_sideCountsSources
#print axioms isLeast_geomSideCountsSources

end UnilluminableRooms
