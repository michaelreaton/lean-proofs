import UnilluminableRooms.UnilluminableRoomsCycle

/-!
# Rooms with `n` sources: the local geometry at A-points

Every tile of `T` has exactly one A-vertex.  Around an A-point `a` the eight tiles are numbered
counterclockwise, `tileA a k` being the sector between the directions `dir k` and `dir (k + 1)`
(`dir 0` points east).  Even directions point to the four adjacent C-points (the *spokes*), odd
ones to the four diagonal B-points.  This file proves, by finite computation, which tiles contain
which lattice points near `a`, and the facts about a fan of eight tiles that the counting proof
uses (`fan_facts`, `fan_deficit`, `fan_zero`).
-/

namespace UnilluminableRooms
namespace Sources

/-- The eight unit directions at a lattice point, counterclockwise from east. -/
def dir : Fin 8 → Pt := ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

/-- The tile of sector `k` at the A-point `a`: the triangle `a`, `a + dir k`, `a + dir (k+1)`. -/
def tileA (a : Pt) : Fin 8 → Tile := ![⟨a.1, a.2, false⟩, ⟨a.1, a.2, true⟩, ⟨a.1 - 1, a.2, true⟩,
  ⟨a.1 - 1, a.2, false⟩, ⟨a.1 - 1, a.2 - 1, true⟩, ⟨a.1 - 1, a.2 - 1, false⟩,
  ⟨a.1, a.2 - 1, false⟩, ⟨a.1, a.2 - 1, true⟩]

/-- The A-point across the outer edge of sector `k`, relative to `a`. -/
def oA : Fin 8 → Pt := ![(2, 0), (0, 2), (0, 2), (-2, 0), (-2, 0), (0, -2), (0, -2), (2, 0)]

/-- The sector of that A-point that contains the outer edge. -/
def oS : Fin 8 → Fin 8 := ![3, 6, 5, 0, 7, 2, 1, 4]

theorem isA_iff (a : Pt) : IsAPoint a ↔ a.1 % 2 = 0 ∧ a.2 % 2 = 0 := by
  unfold IsAPoint; simp only [Int.even_iff]

theorem dir_inj {k k' : Fin 8} (h : dir k = dir k') : k = k' := by
  revert k k'; decide

theorem dir_add_four (k : Fin 8) : dir (k + 4) = - dir k := by
  fin_cases k <;> rfl

theorem isA_add_dir_dir {a : Pt} (ha : IsAPoint a) (k : Fin 8) :
    IsAPoint (a + dir k + dir k) := by
  rw [isA_iff] at ha ⊢
  obtain ⟨x, y⟩ := a
  fin_cases k <;> simp [dir] <;> omega

theorem isA_add_oA {a : Pt} (ha : IsAPoint a) (k : Fin 8) : IsAPoint (a + oA k) := by
  rw [isA_iff] at ha ⊢
  obtain ⟨x, y⟩ := a
  fin_cases k <;> simp [oA] <;> omega

theorem not_isA_add_dir {a : Pt} (ha : IsAPoint a) (k : Fin 8) : ¬ IsAPoint (a + dir k) := by
  rw [isA_iff] at ha ⊢
  obtain ⟨x, y⟩ := a
  fin_cases k <;> simp [dir] <;> omega

/-- The vertices of `tileA a k`. -/
theorem mem_tileA {a : Pt} (ha : IsAPoint a) (k : Fin 8) (p : Pt) :
    p ∈ (tileA a k).verts ↔ p = a ∨ p = a + dir k ∨ p = a + dir (k + 1) := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨p1, p2⟩ := p
  rw [mem_verts_iff]
  fin_cases k <;> simp only [tileA, dir, MemLin, Prod.mk.injEq] <;> simp <;> omega

/-- The tiles at an A-point are its eight sectors. -/
theorem mem_verts_A {a : Pt} (ha : IsAPoint a) (t : Tile) :
    a ∈ t.verts ↔ ∃ k, t = tileA a k := by
  constructor
  · intro h
    rw [isA_iff] at ha
    obtain ⟨x, y⟩ := a
    obtain ⟨i, j, u⟩ := t
    rw [mem_verts_iff] at h
    simp only [MemLin] at h
    have hi : i = x ∨ i = x - 1 := by omega
    have hj : j = y ∨ j = y - 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> cases u
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨k, rfl⟩
    exact (mem_tileA ha k a).2 (Or.inl rfl)

/-- Every tile has an A-vertex. -/
theorem exists_A_vertex (t : Tile) : ∃ a, IsAPoint a ∧ a ∈ t.verts := by
  obtain ⟨i, j, u⟩ := t
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> cases u
  · exact ⟨(i, j), (isA_iff _).2 ⟨hi, hj⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i, j), (isA_iff _).2 ⟨hi, hj⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i, j + 1), (isA_iff _).2 ⟨hi, by omega⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i, j + 1), (isA_iff _).2 ⟨hi, by omega⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i + 1, j), (isA_iff _).2 ⟨by omega, hj⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i + 1, j), (isA_iff _).2 ⟨by omega, hj⟩, by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i + 1, j + 1), (isA_iff _).2 ⟨by omega, by omega⟩,
      by rw [mem_verts_iff]; simp [MemLin]; omega⟩
  · exact ⟨(i + 1, j + 1), (isA_iff _).2 ⟨by omega, by omega⟩,
      by rw [mem_verts_iff]; simp [MemLin]; omega⟩

/-- A tile has only one A-vertex. -/
theorem A_vertex_unique {a a' : Pt} (ha : IsAPoint a) (ha' : IsAPoint a') {t : Tile}
    (h : a ∈ t.verts) (h' : a' ∈ t.verts) : a = a' := by
  obtain ⟨k, rfl⟩ := (mem_verts_A ha t).1 h
  rcases (mem_tileA ha k a').1 h' with e | e | e
  · exact e.symm
  · exact absurd (e ▸ ha') (not_isA_add_dir ha k)
  · exact absurd (e ▸ ha') (not_isA_add_dir ha (k + 1))

theorem tileA_inj {a a' : Pt} (ha : IsAPoint a) (ha' : IsAPoint a') {k k' : Fin 8}
    (h : tileA a k = tileA a' k') : a = a' ∧ k = k' := by
  have e : a = a' := A_vertex_unique ha ha' ((mem_tileA ha k a).2 (Or.inl rfl))
    (h ▸ (mem_tileA ha' k' a').2 (Or.inl rfl))
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨x, y⟩ := a
  revert h
  fin_cases k <;> fin_cases k' <;> simp [tileA] <;> omega

theorem pair_radial {a : Pt} (ha : IsAPoint a) (k : Fin 8) (t : Tile) :
    (a ∈ t.verts ∧ a + dir k ∈ t.verts) ↔ t = tileA a (k - 1) ∨ t = tileA a k := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff, mem_verts_iff]
  fin_cases k <;> cases u <;> simp [tileA, dir, MemLin] <;> omega

theorem pair_outer {a : Pt} (ha : IsAPoint a) (k : Fin 8) (t : Tile) :
    (a + dir k ∈ t.verts ∧ a + dir (k + 1) ∈ t.verts) ↔
      t = tileA a k ∨ t = tileA (a + oA k) (oS k) := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff, mem_verts_iff]
  fin_cases k <;> cases u <;> simp [tileA, dir, oA, oS, MemLin] <;> omega

/-- The four tiles at the C-point `a + dir k` (`k` even). -/
theorem mem_C {a : Pt} (ha : IsAPoint a) (k : Fin 8) (hk : k.val % 2 = 0) (t : Tile) :
    a + dir k ∈ t.verts ↔ t = tileA a (k - 1) ∨ t = tileA a k ∨
      t = tileA (a + dir k + dir k) (k + 3) ∨ t = tileA (a + dir k + dir k) (k + 4) := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff]
  fin_cases k <;> simp at hk <;> cases u <;> simp [tileA, dir, MemLin] <;> omega

/-- The eight tiles at the B-point `a + dir k` (`k` odd). -/
theorem mem_B {a : Pt} (ha : IsAPoint a) (k : Fin 8) (hk : k.val % 2 = 1) (t : Tile)
    (h : a + dir k ∈ t.verts) : t = tileA a (k - 1) ∨ t = tileA a k ∨
      t = tileA (a + dir (k - 1) + dir (k - 1)) (k + 1) ∨
      t = tileA (a + dir (k - 1) + dir (k - 1)) (k + 2) ∨
      t = tileA (a + dir k + dir k) (k + 3) ∨ t = tileA (a + dir k + dir k) (k + 4) ∨
      t = tileA (a + dir (k + 1) + dir (k + 1)) (k + 5) ∨
      t = tileA (a + dir (k + 1) + dir (k + 1)) (k + 6) := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff] at h
  fin_cases k <;> simp at hk <;> cases u <;> simp [tileA, dir, MemLin] at h ⊢ <;> omega

/-- A step from an A-point goes in one of the eight directions. -/
theorem step_A {a q : Pt} (ha : IsAPoint a) (h : IsStep a q) : ∃ k, q = a + dir k := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨p, r⟩ := q
  unfold IsStep at h
  simp only at h
  have hx : p = x + 1 ∨ p = x ∨ p = x - 1 := by omega
  have hy : r = y + 1 ∨ r = y ∨ r = y - 1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact ⟨1, by simp [dir]⟩
  · exact ⟨0, by simp [dir]⟩
  · exact ⟨7, by simp [dir]; ring⟩
  · exact ⟨2, by simp [dir]⟩
  · omega
  · exact ⟨6, by simp [dir]; ring⟩
  · exact ⟨3, by simp [dir]; ring⟩
  · exact ⟨4, by simp [dir]; ring⟩
  · exact ⟨5, by simp [dir]; constructor <;> ring⟩

/-! ### Boundary edges in terms of the two tiles on an edge -/

theorem bdry_iff_pair (R : Finset Tile) {p q : Pt} {t₁ t₂ : Tile} (hpq : p ≠ q) (h₁₂ : t₁ ≠ t₂)
    (h : ∀ t, (p ∈ t.verts ∧ q ∈ t.verts) ↔ t = t₁ ∨ t = t₂) :
    IsBdryEdge R p q ↔ (t₁ ∈ R ↔ t₂ ∉ R) := by
  constructor
  · rintro ⟨_, t, ⟨ht, hp, hq⟩, hu⟩
    rcases (h t).1 ⟨hp, hq⟩ with rfl | rfl
    · exact ⟨fun _ h2 => h₁₂ (hu _ ⟨h2, (h t₂).2 (Or.inr rfl)⟩).symm, fun _ => ht⟩
    · exact ⟨fun h1 _ => h₁₂ (hu _ ⟨h1, (h t₁).2 (Or.inl rfl)⟩), fun h2 => absurd ht h2⟩
  · intro hx
    refine ⟨hpq, ?_⟩
    by_cases h0 : t₁ ∈ R
    · refine ⟨t₁, ⟨h0, (h t₁).2 (Or.inl rfl)⟩, fun t ⟨ht, hp, hq⟩ => ?_⟩
      rcases (h t).1 ⟨hp, hq⟩ with rfl | rfl
      · rfl
      · exact absurd ht (hx.1 h0)
    · have h1 : t₂ ∈ R := by by_contra h1; exact h0 (hx.2 h1)
      refine ⟨t₂, ⟨h1, (h t₂).2 (Or.inr rfl)⟩, fun t ⟨ht, hp, hq⟩ => ?_⟩
      rcases (h t).1 ⟨hp, hq⟩ with rfl | rfl
      · exact absurd ht h0
      · rfl

theorem tileA_ne_pred (a : Pt) (k : Fin 8) : tileA a (k - 1) ≠ tileA a k := by
  fin_cases k <;> simp [tileA] <;> omega

theorem tileA_ne_outer (a : Pt) (k : Fin 8) : tileA a k ≠ tileA (a + oA k) (oS k) := by
  fin_cases k <;> simp [tileA, oA, oS] <;> omega

theorem dir_ne_zero (k : Fin 8) : dir k ≠ 0 := by
  fin_cases k <;> decide

theorem bdry_radial (R : Finset Tile) {a : Pt} (ha : IsAPoint a) (k : Fin 8) :
    IsBdryEdge R a (a + dir k) ↔ (tileA a (k - 1) ∈ R ↔ tileA a k ∉ R) :=
  bdry_iff_pair R (fun e => dir_ne_zero k (by simpa using e.symm)) (tileA_ne_pred a k)
    (pair_radial ha k)

theorem bdry_outer (R : Finset Tile) {a : Pt} (ha : IsAPoint a) (k : Fin 8) :
    IsBdryEdge R (a + dir k) (a + dir (k + 1)) ↔
      (tileA a k ∈ R ↔ tileA (a + oA k) (oS k) ∉ R) :=
  bdry_iff_pair R (fun e => by
      have := add_left_cancel e
      revert this; fin_cases k <;> decide)
    (tileA_ne_outer a k) (pair_outer ha k)

/-! ### Fans of eight tiles -/

/-- Membership of the eight sectors at `a` in `R`. -/
def fb (R : Finset Tile) (a : Pt) (k : Fin 8) : Bool := decide (tileA a k ∈ R)

/-- The radial edge `k` (between sectors `k - 1` and `k`) separates a tile in `R` from one not
in `R`. -/
def trans (b : Fin 8 → Bool) (k : Fin 8) : Bool := b (k - 1) != b k

/-- The number of tiles on the radial edge `k`. -/
def nearK (b : Fin 8 → Bool) (k : Fin 8) : ℕ := (b (k - 1)).toNat + (b k).toNat

/-- Full spokes: both tiles along the edge to an adjacent C-point. -/
def rS (b : Fin 8 → Bool) : ℕ := (Finset.univ.filter fun k : Fin 8 => k.val % 2 = 0 ∧ nearK b k = 2).card

/-- Partial spokes: one tile along the edge to an adjacent C-point. -/
def lS (b : Fin 8 → Bool) : ℕ := (Finset.univ.filter fun k : Fin 8 => k.val % 2 = 0 ∧ nearK b k = 1).card

/-- The number of boundary edges at the point. -/
def tcnt (b : Fin 8 → Bool) : ℕ := (Finset.univ.filter fun k : Fin 8 => trans b k = true).card

/-- Two opposite radial edges are boundary edges (a flat point). -/
def flatB (b : Fin 8 → Bool) : Bool := (List.finRange 8).any fun k => trans b k && trans b (k + 4)

theorem flatB_iff (b : Fin 8 → Bool) :
    flatB b = true ↔ ∃ k : Fin 8, trans b k = true ∧ trans b (k + 4) = true := by
  simp [flatB]

/-- A fan with exactly two boundary edges: at most two partial spokes, and flat exactly when it
has four tiles. -/
theorem fan_facts : ∀ b : Fin 8 → Bool, tcnt b = 2 →
    lS b ≤ 2 ∧ (flatB b = true ↔ 2 * rS b + lS b = 4) := by
  decide +kernel

/-- Sectors `k₀` and `k₀ + 1`. -/
def pat2 (k₀ k : Fin 8) : Bool := k == k₀ || k == k₀ + 1

/-- Sectors `k₀ - 2` to `k₀ + 1`. -/
def pat4 (k₀ k : Fin 8) : Bool := k == k₀ - 2 || k == k₀ - 1 || k == k₀ || k == k₀ + 1

/-- The fan of a deficient vertex: two tiles on either side of a diagonal. -/
theorem fan_deficit : ∀ b : Fin 8 → Bool, tcnt b = 2 → rS b = 0 → lS b = 2 →
    ∃ k₀ : Fin 8, k₀.val % 2 = 0 ∧ ∀ k, b k = pat2 k₀ k := by
  decide +kernel

/-- A flat fan with one full and two partial spokes: four tiles centred on the full spoke. -/
theorem fan_zero_aux : ∀ b : Fin 8 → Bool, (tcnt b = 2 ∧ rS b = 1 ∧ lS b = 2 ∧ flatB b = true) →
    ∃ k₀ : Fin 8, k₀.val % 2 = 0 ∧ ∀ k, b k = pat4 k₀ k := by
  decide +kernel

theorem fan_zero (b : Fin 8 → Bool) (h1 : tcnt b = 2) (h2 : rS b = 1) (h3 : lS b = 2)
    (h4 : flatB b = true) : ∃ k₀ : Fin 8, k₀.val % 2 = 0 ∧ ∀ k, b k = pat4 k₀ k :=
  fan_zero_aux b ⟨h1, h2, h3, h4⟩

/-- A fan that is neither empty nor full has a boundary edge. -/
theorem fan_trans : ∀ b : Fin 8 → Bool, (∃ k, b k = true) → (∃ k, b k = false) →
    ∃ k, trans b k = true := by
  decide +kernel

/-- The credit of a boundary A-vertex, and its three cases. -/
theorem credit_cases (r l d f : ℕ) (hl : l ≤ 2) (hd : d ≤ l)
    (hf : f = if 2 * r + l = 4 then 1 else 0) :
    ((3 * r + l + 2 - f - 3 * d : ℤ) = -2 ∧ r = 0 ∧ l = 2 ∧ d = 2) ∨
    ((3 * r + l + 2 - f - 3 * d : ℤ) < 2 * r ∧ r = 1 ∧ l = 2 ∧ d = 2 ∧ 2 * r + l = 4) ∨
    (2 * r : ℤ) ≤ 3 * r + l + 2 - f - 3 * d := by
  split_ifs at hf <;> subst hf <;> omega

end Sources
end UnilluminableRooms
