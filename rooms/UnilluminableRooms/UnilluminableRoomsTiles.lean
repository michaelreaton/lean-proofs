import UnilluminableRooms.UnilluminableRoomsStatement

/-!
# Unilluminable rooms: geometry of the tiling `T`

Concrete facts about tiles of `T`: which tiles contain a lattice point, which pairs of lattice
points span tile edges, and the two tiles on either side of an edge (the column structure used
by the parity fill).
-/

namespace UnilluminableRooms

/-- Tile membership as linear arithmetic (after a case split on `upper`). -/
def MemLin (x y : ℤ) (t : Tile) : Prop :=
  0 ≤ x - t.i ∧ x - t.i ≤ 1 ∧ 0 ≤ y - t.j ∧ y - t.j ≤ 1 ∧
    (if t.upper then ((t.i + t.j) % 2 = 0 ∧ x - t.i ≤ y - t.j) ∨
        ((t.i + t.j) % 2 = 1 ∧ 1 ≤ x - t.i + (y - t.j))
     else ((t.i + t.j) % 2 = 0 ∧ y - t.j ≤ x - t.i) ∨
        ((t.i + t.j) % 2 = 1 ∧ x - t.i + (y - t.j) ≤ 1))

theorem mem_verts_iff (x y : ℤ) (t : Tile) : (x, y) ∈ t.verts ↔ MemLin x y t := by
  obtain ⟨i, j, u⟩ := t
  simp only [Tile.verts, MemLin, Int.even_iff]
  cases u <;> split_ifs <;> simp <;> omega

theorem mem_verts_iff' (p : Pt) (t : Tile) : p ∈ t.verts ↔ MemLin p.1 p.2 t :=
  mem_verts_iff p.1 p.2 t

/-- The eight tiles that can contain `p`. -/
def cand (p : Pt) : List Tile :=
  [⟨p.1 - 1, p.2 - 1, false⟩, ⟨p.1 - 1, p.2 - 1, true⟩, ⟨p.1, p.2 - 1, false⟩,
   ⟨p.1, p.2 - 1, true⟩, ⟨p.1 - 1, p.2, false⟩, ⟨p.1 - 1, p.2, true⟩, ⟨p.1, p.2, false⟩,
   ⟨p.1, p.2, true⟩]

theorem mem_cand_of_mem_verts {p : Pt} {t : Tile} (h : p ∈ t.verts) : t ∈ cand p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff] at h
  simp only [MemLin] at h
  have hi : i = x - 1 ∨ i = x := by omega
  have hj : j = y - 1 ∨ j = y := by omega
  simp only [cand, List.mem_cons, Tile.mk.injEq, List.not_mem_nil, or_false]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> cases u <;> simp

/-- `p` and `q` are the two ends of a tile edge. -/
def IsStep (p q : Pt) : Prop :=
  (q.1 - p.1 = 0 ∧ (q.2 - p.2 = 1 ∨ q.2 - p.2 = -1)) ∨
  (q.2 - p.2 = 0 ∧ (q.1 - p.1 = 1 ∨ q.1 - p.1 = -1)) ∨
  ((q.1 - p.1 = 1 ∨ q.1 - p.1 = -1) ∧ (q.2 - p.2 = 1 ∨ q.2 - p.2 = -1) ∧ (p.1 + p.2) % 2 = 0)

theorem isStep_of_mem {p q : Pt} {t : Tile} (hp : p ∈ t.verts) (hq : q ∈ t.verts) (hne : p ≠ q) :
    IsStep p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨i, j, u⟩ := t
  rw [mem_verts_iff] at hp hq
  simp only [ne_eq, Prod.mk.injEq] at hne
  simp only [IsStep]
  cases u <;> simp only [MemLin, ite_true, ite_false, Bool.false_eq_true] at hp hq <;> omega

theorem isStep_symm {p q : Pt} (h : IsStep p q) : IsStep q p := by
  unfold IsStep at *; omega

theorem isStep_ne {p q : Pt} (h : IsStep p q) : p ≠ q := by
  intro e; subst e; unfold IsStep at h; omega

/-- Consecutive points of a step are not both A-points. -/
theorem not_both_A {p q : Pt} (h : IsStep p q) (hp : IsAPoint p) : ¬ IsAPoint q := by
  unfold IsStep at h
  unfold IsAPoint at *
  simp only [Int.even_iff] at *
  omega

/-- Two distinct tiles contain the two ends of a step. -/
theorem two_tiles {p q : Pt} (hs : IsStep p q) :
    ∃ t₁ t₂ : Tile, t₁ ≠ t₂ ∧ p ∈ t₁.verts ∧ q ∈ t₁.verts ∧ p ∈ t₂.verts ∧ q ∈ t₂.verts := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [IsStep] at hs
  simp only [mem_verts_iff]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · -- vertical edge on the line `x`, rows `min y y'`
    by_cases hp : (x + min y y') % 2 = 0
    · refine ⟨⟨x - 1, min y y', true⟩, ⟨x, min y y', true⟩, by simp, ?_⟩
      simp only [MemLin, ite_true, ite_false, Bool.false_eq_true]; omega
    · refine ⟨⟨x - 1, min y y', false⟩, ⟨x, min y y', false⟩, by simp, ?_⟩
      simp only [MemLin, ite_true, ite_false, Bool.false_eq_true]; omega
  · -- horizontal edge on the line `y`, column `min x x'`
    refine ⟨⟨min x x', y - 1, true⟩, ⟨min x x', y, false⟩, by simp, ?_⟩
    simp only [MemLin, ite_true, ite_false, Bool.false_eq_true]; omega
  · refine ⟨⟨min x x', min y y', false⟩, ⟨min x x', min y y', true⟩, by simp, ?_⟩
    simp only [MemLin, ite_true, ite_false, Bool.false_eq_true]; omega

theorem exists_other_tile {p q : Pt} {t : Tile} (hp : p ∈ t.verts) (hq : q ∈ t.verts)
    (hne : p ≠ q) : ∃ t', t' ≠ t ∧ p ∈ t'.verts ∧ q ∈ t'.verts := by
  obtain ⟨t₁, t₂, h12, a1, b1, a2, b2⟩ := two_tiles (isStep_of_mem hp hq hne)
  by_cases h : t₁ = t
  · exact ⟨t₂, fun e => h12 (h.trans e.symm), a2, b2⟩
  · exact ⟨t₁, h, a1, b1⟩

/-! ### Columns -/

theorem false_eq_decide_iff (P : Prop) [Decidable P] : (false = decide P) ↔ ¬ P := by
  by_cases h : P <;> simp [h]

theorem true_eq_decide_iff (P : Prop) [Decidable P] : (true = decide P) ↔ P := by
  by_cases h : P <;> simp [h]

/-- The tile at height `h` in column `i`: heights `2j` and `2j+1` are the lower and upper
triangles of the square `[i,i+1]×[j,j+1]`. -/
def tileAt (i h : ℤ) : Tile := ⟨i, h / 2, decide (h % 2 = 1)⟩

/-- The height of a tile in its column. -/
def height (t : Tile) : ℤ := 2 * t.j + (if t.upper then 1 else 0)

theorem tileAt_height (t : Tile) : tileAt t.i (height t) = t := by
  obtain ⟨i, j, u⟩ := t
  cases u <;> simp [tileAt, height] <;> omega

theorem tileAt_ne_succ (i h : ℤ) : tileAt i h ≠ tileAt i (h + 1) := by
  simp only [tileAt, ne_eq, Tile.mk.injEq, true_and, not_and]
  intro _
  by_cases h1 : h % 2 = 1
  · have : ¬ (h + 1) % 2 = 1 := by omega
    simp [h1, this]
  · have : (h + 1) % 2 = 1 := by omega
    simp [h1, this]

/-- The column key of a non-vertical step: its column and the height of the tile just below. -/
def stepKey (p q : Pt) : Option (ℤ × ℤ) :=
  if p.1 = q.1 then none
  else if p.2 = q.2 then some (min p.1 q.1, 2 * p.2 - 1)
  else some (min p.1 q.1, 2 * min p.2 q.2)

theorem stepKey_symm (p q : Pt) : stepKey p q = stepKey q p := by
  unfold stepKey
  by_cases h1 : p.1 = q.1
  · simp [h1]
  · have h1' : ¬ q.1 = p.1 := fun h => h1 h.symm
    by_cases h2 : p.2 = q.2
    · simp [h1, h1', h2, min_comm]
    · have h2' : ¬ q.2 = p.2 := fun h => h2 h.symm
      simp [h1, h1', h2, h2', min_comm]

/-- The tiles containing both ends of a non-vertical step with key `(i, h)` are exactly the tiles
at heights `h` and `h + 1` of column `i`. -/
theorem mem_both_iff_of_key {p q : Pt} (hs : IsStep p q) {i h : ℤ}
    (hk : stepKey p q = some (i, h)) (t : Tile) :
    (p ∈ t.verts ∧ q ∈ t.verts) ↔ (t = tileAt i h ∨ t = tileAt i (h + 1)) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨a, c, u⟩ := t
  simp only [stepKey] at hk
  simp only [IsStep] at hs
  rw [mem_verts_iff, mem_verts_iff]
  simp only [tileAt, Tile.mk.injEq]
  by_cases h1 : x = x'
  · simp [h1] at hk
  · simp only [h1, ite_false] at hk
    by_cases h2 : y = y'
    · simp only [h2, ite_true, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨hi, hh⟩ := hk
      subst hi hh
      cases u <;> simp only [MemLin, ite_true, ite_false, Bool.false_eq_true, false_eq_decide_iff,
        true_eq_decide_iff] <;> omega
    · simp only [h2, ite_false, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨hi, hh⟩ := hk
      subst hi hh
      cases u <;> simp only [MemLin, ite_true, ite_false, Bool.false_eq_true, false_eq_decide_iff,
        true_eq_decide_iff] <;> omega

/-- The two ends of the edge between heights `h` and `h + 1` of column `i`. -/
def edgeAt (i h : ℤ) : Pt × Pt :=
  if h % 2 = 1 then ((i, h / 2 + 1), (i + 1, h / 2 + 1))
  else if (i + h / 2) % 2 = 0 then ((i, h / 2), (i + 1, h / 2 + 1))
  else ((i + 1, h / 2), (i, h / 2 + 1))

theorem edgeAt_step (i h : ℤ) : IsStep (edgeAt i h).1 (edgeAt i h).2 := by
  unfold edgeAt IsStep
  split_ifs <;> simp <;> omega

theorem edgeAt_key (i h : ℤ) : stepKey (edgeAt i h).1 (edgeAt i h).2 = some (i, h) := by
  unfold edgeAt stepKey
  split_ifs <;> simp_all <;> omega

/-- A non-vertical step with key `(i, h)` is the edge `edgeAt i h`, in one of its orientations. -/
theorem eq_edgeAt_of_key {p q : Pt} (hs : IsStep p q) {i h : ℤ}
    (hk : stepKey p q = some (i, h)) :
    (p = (edgeAt i h).1 ∧ q = (edgeAt i h).2) ∨ (p = (edgeAt i h).2 ∧ q = (edgeAt i h).1) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [stepKey] at hk
  simp only [IsStep] at hs
  unfold edgeAt
  by_cases h1 : x = x'
  · simp [h1] at hk
  · simp only [h1, ite_false] at hk
    by_cases h2 : y = y'
    · simp only [h2, ite_true, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨hi, hh⟩ := hk
      subst hi hh
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · simp only [h2, ite_false, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨hi, hh⟩ := hk
      subst hi hh
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end UnilluminableRooms
