import UnilluminableRooms.UnilluminableRoomsSourcesCert

/-!
# The straight snakes `Γₙ` and the pinwheel: definitions and kernel certificates

The straight snake `Γₙ` (arXiv:2611.13226v1, Appendix B.1, `n ≥ 2`, `d = 4(n-1)`) is the union of
the tiles `memP n`, read off from its vertex list: in the row of squares `[*,*]×[1,2]` the lower
tiles of the columns `0`, `2` and the odd columns from `3` to `d-1`; in the row `[*,*]×[0,1]` both
tiles of the columns `-1` to `d` and the lower tiles of the columns `-2` and `d+1`; in the row
`[*,*]×[-1,0]` both tiles of the columns `≡ 0, 3 (mod 4)` from `-1` to `d`; in the row
`[*,*]×[-2,-1]` the upper tiles of the column `-1` and the columns `≡ 0 (mod 4)` from `4` to `d`.

For `n = 2, 3, 4` and the pinwheel (Theorem 3.1) the kernel checks the boundary cycle, the corner
condition and the sources (`Cert.chkAll`).  `Γ₄` is the base room of the uniform proof in
`UnilluminableRooms/UnilluminableRoomsSourcesSnake.lean`.
-/

namespace UnilluminableRooms
namespace Sources
namespace Snake

/-- The tiles of the straight snake `Γₙ`. -/
def memP (n : ℕ) (t : Tile) : Prop :=
  (t.j = 1 ∧ t.upper = false ∧
      (t.i = 0 ∨ t.i = 2 ∨ (t.i % 2 = 1 ∧ 3 ≤ t.i ∧ t.i ≤ 4 * (n : ℤ) - 5))) ∨
    (t.j = 0 ∧ ((-1 ≤ t.i ∧ t.i ≤ 4 * (n : ℤ) - 4) ∨
      (t.upper = false ∧ (t.i = -2 ∨ t.i = 4 * (n : ℤ) - 3)))) ∨
    (t.j = -1 ∧ (t.i % 4 = 0 ∨ t.i % 4 = 3) ∧ -1 ≤ t.i ∧ t.i ≤ 4 * (n : ℤ) - 4) ∨
    (t.j = -2 ∧ t.upper = true ∧ ((t.i % 4 = 0 ∧ 4 ≤ t.i ∧ t.i ≤ 4 * (n : ℤ) - 4) ∨ t.i = -1))

instance (n : ℕ) : DecidablePred (memP n) := fun t => by unfold memP; infer_instance

/-- The tiles of the box `[-2, d+2] × [-2, 2]`. -/
def boxL (n : ℕ) : List Tile :=
  (List.range (4 * n)).flatMap fun (a : ℕ) => (List.range 4).flatMap fun (b : ℕ) =>
    [⟨(a : ℤ) - 2, (b : ℤ) - 2, false⟩, ⟨(a : ℤ) - 2, (b : ℤ) - 2, true⟩]

/-- The tiles of `Γₙ` as a list. -/
def WL (n : ℕ) : List Tile := (boxL n).filter fun t => decide (memP n t)

/-- The straight snake `Γₙ`. -/
def Rn (n : ℕ) : Finset Tile := (WL n).toFinset

theorem mem_boxL {n : ℕ} {t : Tile} :
    t ∈ boxL n ↔ -2 ≤ t.i ∧ t.i ≤ 4 * (n : ℤ) - 3 ∧ -2 ≤ t.j ∧ t.j ≤ 1 := by
  obtain ⟨i, j, u⟩ := t
  simp only [boxL, List.mem_flatMap, List.mem_range, List.mem_cons, Tile.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, b, hb, (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(i + 2).toNat, by omega, (j + 2).toNat, by omega, ?_⟩
    cases u <;> simp <;> omega

theorem mem_Rn {n : ℕ} (hn : 2 ≤ n) {t : Tile} : t ∈ Rn n ↔ memP n t := by
  unfold Rn WL
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff, mem_boxL]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨i, j, u⟩ := t
    simp only [memP] at h
    cases u <;> simp at h ⊢ <;> omega

/-! ### Concrete rooms -/

def W2 : List Tile := [⟨-2, 0, false⟩, ⟨-1, -2, true⟩, ⟨-1, -1, false⟩, ⟨-1, -1, true⟩, ⟨-1, 0, false⟩, ⟨-1, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨3, -1, false⟩, ⟨3, -1, true⟩, ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨4, -2, true⟩, ⟨4, -1, false⟩, ⟨4, -1, true⟩, ⟨4, 0, false⟩, ⟨4, 0, true⟩, ⟨5, 0, false⟩]

def cyc2L : List Pt := [(-2, 0), (-1, 0), (-1, -1), (0, -2), (0, -1), (1, -1), (1, 0), (2, 0), (3, 0), (3, -1), (4, -1), (4, -2), (5, -1), (5, 0), (6, 0), (5, 1), (4, 1), (4, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 2), (0, 1), (-1, 1)]

def W3 : List Tile := [⟨-2, 0, false⟩, ⟨-1, -2, true⟩, ⟨-1, -1, false⟩, ⟨-1, -1, true⟩, ⟨-1, 0, false⟩, ⟨-1, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨3, -1, false⟩, ⟨3, -1, true⟩, ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨4, -2, true⟩, ⟨4, -1, false⟩, ⟨4, -1, true⟩, ⟨4, 0, false⟩, ⟨4, 0, true⟩, ⟨5, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩, ⟨6, 0, false⟩, ⟨6, 0, true⟩, ⟨7, -1, false⟩, ⟨7, -1, true⟩, ⟨7, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨8, -2, true⟩, ⟨8, -1, false⟩, ⟨8, -1, true⟩, ⟨8, 0, false⟩, ⟨8, 0, true⟩, ⟨9, 0, false⟩]

def cyc3L : List Pt := [(-2, 0), (-1, 0), (-1, -1), (0, -2), (0, -1), (1, -1), (1, 0), (2, 0), (3, 0), (3, -1), (4, -1), (4, -2), (5, -1), (5, 0), (6, 0), (7, 0), (7, -1), (8, -1), (8, -2), (9, -1), (9, 0), (10, 0), (9, 1), (8, 1), (8, 2), (7, 1), (6, 1), (6, 2), (5, 1), (4, 1), (4, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 2), (0, 1), (-1, 1)]

def W4 : List Tile := [⟨-2, 0, false⟩, ⟨-1, -2, true⟩, ⟨-1, -1, false⟩, ⟨-1, -1, true⟩, ⟨-1, 0, false⟩, ⟨-1, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨3, -1, false⟩, ⟨3, -1, true⟩, ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨4, -2, true⟩, ⟨4, -1, false⟩, ⟨4, -1, true⟩, ⟨4, 0, false⟩, ⟨4, 0, true⟩, ⟨5, 0, false⟩, ⟨5, 0, true⟩, ⟨5, 1, false⟩, ⟨6, 0, false⟩, ⟨6, 0, true⟩, ⟨7, -1, false⟩, ⟨7, -1, true⟩, ⟨7, 0, false⟩, ⟨7, 0, true⟩, ⟨7, 1, false⟩, ⟨8, -2, true⟩, ⟨8, -1, false⟩, ⟨8, -1, true⟩, ⟨8, 0, false⟩, ⟨8, 0, true⟩, ⟨9, 0, false⟩, ⟨9, 0, true⟩, ⟨9, 1, false⟩, ⟨10, 0, false⟩, ⟨10, 0, true⟩, ⟨11, -1, false⟩, ⟨11, -1, true⟩, ⟨11, 0, false⟩, ⟨11, 0, true⟩, ⟨11, 1, false⟩, ⟨12, -2, true⟩, ⟨12, -1, false⟩, ⟨12, -1, true⟩, ⟨12, 0, false⟩, ⟨12, 0, true⟩, ⟨13, 0, false⟩]

def cyc4L : List Pt := [(-2, 0), (-1, 0), (-1, -1), (0, -2), (0, -1), (1, -1), (1, 0), (2, 0), (3, 0), (3, -1), (4, -1), (4, -2), (5, -1), (5, 0), (6, 0), (7, 0), (7, -1), (8, -1), (8, -2), (9, -1), (9, 0), (10, 0), (11, 0), (11, -1), (12, -1), (12, -2), (13, -1), (13, 0), (14, 0), (13, 1), (12, 1), (12, 2), (11, 1), (10, 1), (10, 2), (9, 1), (8, 1), (8, 2), (7, 1), (6, 1), (6, 2), (5, 1), (4, 1), (4, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 2), (0, 1), (-1, 1)]

def W1 : List Tile := [⟨0, 0, false⟩, ⟨0, -1, true⟩, ⟨0, -1, false⟩, ⟨-1, -1, false⟩, ⟨-1, -1, true⟩, ⟨-2, -1, true⟩, ⟨-1, 0, false⟩, ⟨-1, 0, true⟩, ⟨-1, 1, false⟩, ⟨0, -2, true⟩, ⟨0, 0, true⟩, ⟨1, 0, false⟩]

def cyc1L : List Pt := [(-2, 0), (-1, 0), (-1, 1), (0, 2), (0, 1), (1, 1), (2, 0), (1, 0), (1, -1), (0, -2), (0, -1), (-1, -1)]

/-- A list as a cyclic sequence. -/
def cycF (l : List Pt) (L : ℕ) : Fin (L + 3) → Pt := fun i => l.getD i.val 0

def S1 : List Pt := [(0, 0)]
def S2 : List Pt := [(0, 0), (4, 0)]
def S3 : List Pt := [(0, 0), (4, 0), (8, 0)]
def S4 : List Pt := [(0, 0), (4, 0), (8, 0), (12, 0)]

theorem WL_two : WL 2 = W2 := by decide +kernel
theorem WL_three : WL 3 = W3 := by decide +kernel
theorem WL_four : WL 4 = W4 := by decide +kernel

theorem chk1 : Cert.chkAll W1 (cycF cyc1L 9) S1 = true := by decide +kernel
theorem chk1_conn : Cert.chkConn W1 = true := by decide +kernel
theorem chk2 : Cert.chkAll W2 (cycF cyc2L 22) S2 = true := by decide +kernel
theorem chk3 : Cert.chkAll W3 (cycF cyc3L 35) S3 = true := by decide +kernel
theorem chk4 : Cert.chkAll W4 (cycF cyc4L 48) S4 = true := by decide +kernel

end Snake
end Sources
end UnilluminableRooms
