import UnilluminableRooms.UnilluminableRoomsSourcesLocal

/-!
# Rooms with `n` sources: the counting identity

For a room `R` on `T` with no posts (`IsPostSet R ∅`) and boundary cycle `v`, we prove

  `N - 12 n = ∑_{boundary A-points a} credit a`,

where `N` is the number of turns of the cycle (the number of sides), `n` the number of sources and
`credit a = 3 r + l + 2 - f - 3 d` with `r`, `l` the numbers of full and partial spokes at `a`,
`f = 1` at a flat point and `d` the number of partial spokes whose C-point lies in three tiles.

The only global input is that, along the boundary cycle, each C-point lies between an A-point and a
B-point (it is a corner whose two neighbours on the cycle are not opposite), so that the A-points and
the B-points on the cycle alternate once the C-points are skipped: there are as many B-points in the
room as boundary A-points (`card_IA_eq_card_IB`).  Everything else is double counting of tiles around
A-points and C-points.
-/

namespace UnilluminableRooms
namespace Sources

open Finset

/-! ### Kinds of lattice points -/

def IsBPoint (p : Pt) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 1

def IsCPoint (p : Pt) : Prop := (p.1 + p.2) % 2 = 1

instance : DecidablePred IsBPoint := fun p => by unfold IsBPoint; infer_instance

instance : DecidablePred IsCPoint := fun p => by unfold IsCPoint; infer_instance

theorem kind_cases (p : Pt) : IsAPoint p ∨ IsBPoint p ∨ IsCPoint p := by
  rw [isA_iff]; unfold IsBPoint IsCPoint; omega

theorem B_not_A {p : Pt} (h : IsBPoint p) : ¬ IsAPoint p := by
  rw [isA_iff]; unfold IsBPoint at h; omega

theorem C_not_A {p : Pt} (h : IsCPoint p) : ¬ IsAPoint p := by
  rw [isA_iff]; unfold IsCPoint at h; omega

theorem C_not_B {p : Pt} (h : IsCPoint p) : ¬ IsBPoint p := by
  unfold IsBPoint; unfold IsCPoint at h; omega

theorem step_kinds {p q : Pt} (h : IsStep p q) :
    ¬ (IsAPoint p ∧ IsAPoint q) ∧ ¬ (IsBPoint p ∧ IsBPoint q) ∧ ¬ (IsCPoint p ∧ IsCPoint q) := by
  unfold IsStep at h; rw [isA_iff, isA_iff]; unfold IsBPoint IsCPoint; omega

theorem isC_add_dir {a : Pt} (ha : IsAPoint a) {k : Fin 8} (hk : k.val % 2 = 0) :
    IsCPoint (a + dir k) := by
  rw [isA_iff] at ha; unfold IsCPoint
  obtain ⟨x, y⟩ := a
  fin_cases k <;> simp at hk <;> simp [dir] <;> omega

theorem isB_add_dir {a : Pt} (ha : IsAPoint a) {k : Fin 8} (hk : k.val % 2 = 1) :
    IsBPoint (a + dir k) := by
  rw [isA_iff] at ha; unfold IsBPoint
  obtain ⟨x, y⟩ := a
  fin_cases k <;> simp at hk <;> simp [dir] <;> omega

/-- Two distinct neighbours of a C-point of the same kind are opposite. -/
theorem C_opposite {c q₁ q₂ : Pt} (hc : IsCPoint c) (h₁ : IsStep c q₁) (h₂ : IsStep c q₂)
    (hne : q₁ ≠ q₂) (hk : (IsAPoint q₁ ∧ IsAPoint q₂) ∨ (IsBPoint q₁ ∧ IsBPoint q₂)) :
    c - (q₁ - c) = q₂ := by
  obtain ⟨x, y⟩ := c
  obtain ⟨a, b⟩ := q₁
  obtain ⟨d, e⟩ := q₂
  rw [isA_iff, isA_iff] at hk
  unfold IsBPoint at hk
  unfold IsCPoint at hc
  unfold IsStep at h₁ h₂
  simp only [ne_eq, Prod.mk.injEq] at hne ⊢
  simp only [Prod.mk_sub_mk] at ⊢
  simp only [Prod.mk.injEq]
  omega

/-- Every C-point is `a + dir k` for an A-point `a` and an even `k`. -/
theorem exists_side {c : Pt} (hc : IsCPoint c) :
    ∃ a k, IsAPoint a ∧ k.val % 2 = 0 ∧ a + dir k = c := by
  obtain ⟨x, y⟩ := c
  unfold IsCPoint at hc
  by_cases hx : x % 2 = 1
  · refine ⟨(x - 1, y), 0, (isA_iff _).2 ⟨by simp; omega, by simp; omega⟩, rfl, ?_⟩
    exact Prod.ext (by simp [dir]) (by simp [dir])
  · refine ⟨(x, y - 1), 2, (isA_iff _).2 ⟨by simp; omega, by simp; omega⟩, rfl, ?_⟩
    exact Prod.ext (by simp [dir]) (by simp [dir])

/-- The two A-points next to a C-point. -/
theorem two_sides {a a' : Pt} (ha : IsAPoint a) (ha' : IsAPoint a') {k k' : Fin 8}
    (hk : k.val % 2 = 0) (hk' : k'.val % 2 = 0) (h : a + dir k = a' + dir k') :
    (a = a' ∧ k = k') ∨ (a' = a + dir k + dir k ∧ k' = k + 4) := by
  rw [isA_iff] at ha ha'
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := a'
  fin_cases k <;> simp at hk <;> fin_cases k' <;> simp at hk' <;>
    simp [dir, Prod.ext_iff] at h ⊢ <;> omega

theorem far_ne (a : Pt) (k : Fin 8) : a + dir k + dir k ≠ a := by
  intro h
  have : dir k + dir k = 0 := by
    have h' : a + (dir k + dir k) = a + 0 := by rw [add_zero, ← add_assoc]; exact h
    exact add_left_cancel h'
  revert this; fin_cases k <;> decide

theorem far_back (a : Pt) (k : Fin 8) : a + dir k + dir k + dir (k + 4) = a + dir k := by
  rw [dir_add_four]; abel

theorem far_far (a : Pt) (k : Fin 8) : a + dir k + dir k + dir (k + 4) + dir (k + 4) = a := by
  rw [dir_add_four]; abel

theorem fin8_ne_pred (k : Fin 8) : k - 1 ≠ k := by revert k; decide

theorem fin8_add_four_sub (k : Fin 8) : k + 4 - 1 = k + 3 := by revert k; decide

theorem fin8_ne34 (k : Fin 8) : k + 3 ≠ k + 4 := by revert k; decide

/-- The number of tiles of `R` at a point. -/
def tcount (R : Finset Tile) (p : Pt) : ℕ := (R.filter fun t => p ∈ t.verts).card

theorem nearK_le (b : Fin 8 → Bool) (k : Fin 8) : nearK b k ≤ 2 := by
  unfold nearK; cases b (k - 1) <;> cases b k <;> simp

theorem tcount_C (R : Finset Tile) {a : Pt} (ha : IsAPoint a) {k : Fin 8} (hk : k.val % 2 = 0) :
    tcount R (a + dir k) = nearK (fb R a) k + nearK (fb R (a + dir k + dir k)) (k + 4) := by
  set a' := a + dir k + dir k with ha'def
  have ha' : IsAPoint a' := isA_add_dir_dir ha k
  have hS : R.filter (fun t => a + dir k ∈ t.verts) =
      ({tileA a (k - 1), tileA a k, tileA a' (k + 3), tileA a' (k + 4)} : Finset Tile).filter
        (· ∈ R) := by
    ext t
    simp only [mem_filter, mem_insert, mem_singleton, mem_C ha k hk]
    tauto
  have hne : a ≠ a' := (far_ne a k).symm
  have n1 : tileA a (k - 1) ∉ ({tileA a k, tileA a' (k + 3), tileA a' (k + 4)} : Finset Tile) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun e => fin8_ne_pred k (tileA_inj ha ha e).2, fun e => hne (tileA_inj ha ha' e).1,
      fun e => hne (tileA_inj ha ha' e).1⟩
  have n2 : tileA a k ∉ ({tileA a' (k + 3), tileA a' (k + 4)} : Finset Tile) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hne (tileA_inj ha ha' e).1, fun e => hne (tileA_inj ha ha' e).1⟩
  have n3 : tileA a' (k + 3) ∉ ({tileA a' (k + 4)} : Finset Tile) := by
    simp only [mem_singleton]
    exact fun e => fin8_ne34 k (tileA_inj ha' ha' e).2
  unfold tcount
  rw [hS, card_filter, sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton]
  unfold nearK fb
  rw [fin8_add_four_sub]
  by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a k ∈ R <;>
    by_cases h3 : tileA a' (k + 3) ∈ R <;> by_cases h4 : tileA a' (k + 4) ∈ R <;> simp [h1, h2, h3, h4]

/-! ### Lattice points of a room -/

/-- The lattice points of the room. -/
def pts (R : Finset Tile) : Finset Pt := R.biUnion Tile.verts

theorem mem_pts {R : Finset Tile} {p : Pt} : p ∈ pts R ↔ InRoom R p := by
  simp [pts, InRoom]

def Aset (R : Finset Tile) : Finset Pt := (pts R).filter IsAPoint

def Src (R : Finset Tile) : Finset Pt := (Aset R).filter fun a => ∀ k, tileA a k ∈ R

def KA (R : Finset Tile) : Finset Pt := (Aset R).filter fun a => ¬ ∀ k, tileA a k ∈ R

def Bset (R : Finset Tile) : Finset Pt := (pts R).filter IsBPoint

def Cset (R : Finset Tile) : Finset Pt := (pts R).filter IsCPoint

def C3 (R : Finset Tile) : Finset Pt := (Cset R).filter fun c => tcount R c = 3

def C1 (R : Finset Tile) : Finset Pt := (Cset R).filter fun c => tcount R c = 1

/-- Partial spokes whose C-point lies in three tiles (incoming edges of the A-graph). -/
def dS (R : Finset Tile) (a : Pt) : ℕ :=
  (univ.filter fun k : Fin 8 => k.val % 2 = 0 ∧ nearK (fb R a) k = 1 ∧
    tcount R (a + dir k) = 3).card

def flatN (R : Finset Tile) (a : Pt) : ℕ := if flatB (fb R a) = true then 1 else 0

/-- The credit of a boundary A-point. -/
def credit (R : Finset Tile) (a : Pt) : ℤ :=
  3 * rS (fb R a) + lS (fb R a) + 2 - flatN R a - 3 * dS R a

theorem dS_le (R : Finset Tile) (a : Pt) : dS R a ≤ lS (fb R a) := by
  unfold dS lS
  apply card_le_card
  intro k
  simp only [mem_filter, mem_univ, true_and]
  tauto

theorem interior_iff {R : Finset Tile} {a : Pt} (ha : IsAPoint a) :
    IsInteriorPt R a ↔ ∀ k, tileA a k ∈ R := by
  constructor
  · intro h k; exact h _ ((mem_verts_A ha _).2 ⟨k, rfl⟩)
  · intro h t ht
    obtain ⟨k, rfl⟩ := (mem_verts_A ha t).1 ht
    exact h k

theorem mem_Aset_of_near {R : Finset Tile} {a : Pt} (ha : IsAPoint a) {k : Fin 8}
    (h : 1 ≤ nearK (fb R a) k) : a ∈ Aset R := by
  unfold Aset
  rw [mem_filter, mem_pts]
  refine ⟨?_, ha⟩
  unfold nearK fb at h
  by_cases h1 : tileA a (k - 1) ∈ R
  · exact ⟨_, h1, (mem_tileA ha _ a).2 (Or.inl rfl)⟩
  · by_cases h2 : tileA a k ∈ R
    · exact ⟨_, h2, (mem_tileA ha _ a).2 (Or.inl rfl)⟩
    · simp [h1, h2] at h

theorem mem_Cset_of_near {R : Finset Tile} {a : Pt} (ha : IsAPoint a) {k : Fin 8}
    (hk : k.val % 2 = 0) (h : 1 ≤ nearK (fb R a) k) : a + dir k ∈ Cset R := by
  unfold Cset
  rw [mem_filter, mem_pts]
  refine ⟨?_, isC_add_dir ha hk⟩
  unfold nearK fb at h
  by_cases h1 : tileA a (k - 1) ∈ R
  · refine ⟨_, h1, (mem_tileA ha _ _).2 (Or.inr (Or.inr ?_))⟩
    rw [sub_add_cancel]
  · by_cases h2 : tileA a k ∈ R
    · exact ⟨_, h2, (mem_tileA ha _ _).2 (Or.inr (Or.inl rfl))⟩
    · simp [h1, h2] at h

/-! ### The C-points: one or three tiles -/

theorem C_local : ∀ x₁ x₂ x₃ x₄ : Bool, (x₁ || x₂ || x₃ || x₄) = true →
    ((x₁ != x₂) || (x₂ != x₃) || (x₃ != x₄) || (x₄ != x₁)) = true →
    ((x₁ != x₂) && (x₃ != x₄)) = false → ((x₂ != x₃) && (x₄ != x₁)) = false →
    x₁.toNat + x₂.toNat + (x₃.toNat + x₄.toNat) = 1 ∨
      x₁.toNat + x₂.toNat + (x₃.toNat + x₄.toNat) = 3 := by
  decide

theorem C_nbrs {a q : Pt} (ha : IsAPoint a) {k : Fin 8} (hk : k.val % 2 = 0)
    (h : IsStep (a + dir k) q) :
    q = a ∨ q = a + dir k + dir k ∨ q = a + dir (k + 1) ∨ q = a + dir (k - 1) := by
  rw [isA_iff] at ha
  obtain ⟨x, y⟩ := a
  obtain ⟨p, r⟩ := q
  unfold IsStep at h
  fin_cases k <;> simp at hk <;> simp [dir, Prod.ext_iff] at h ⊢ <;> omega

theorem oA_even {k : Fin 8} (hk : k.val % 2 = 0) : oA k = dir k + dir k ∧ oS k = k + 3 := by
  revert k; decide

theorem oA_odd {k : Fin 8} (hk : k.val % 2 = 0) :
    oA (k - 1) = dir k + dir k ∧ oS (k - 1) = k + 4 := by
  revert k; decide

theorem dir_plus {k : Fin 8} (hk : k.val % 2 = 0) : dir k + dir (k + 2) = dir (k + 1) := by
  revert k; decide

theorem dir_minus {k : Fin 8} (hk : k.val % 2 = 0) : dir k - dir (k + 2) = dir (k - 1) := by
  revert k; decide

/-- A corner C-point lies in exactly one or exactly three tiles. -/
theorem tcount_C_corner {R : Finset Tile} {c : Pt} (hc : IsCPoint c) (hin : InRoom R c)
    (hcorner : IsCorner R c) : tcount R c = 1 ∨ tcount R c = 3 := by
  obtain ⟨a, k, ha, hk, rfl⟩ := exists_side hc
  set a' := a + dir k + dir k with ha'def
  have ha' : IsAPoint a' := isA_add_dir_dir ha k
  rw [tcount_C R ha hk]
  -- the four edges at `c`
  have eA : IsBdryEdge R (a + dir k) a ↔ (tileA a (k - 1) ∈ R ↔ tileA a k ∉ R) :=
    ⟨fun h => (bdry_radial R ha k).1 h.symm, fun h => ((bdry_radial R ha k).2 h).symm⟩
  have eA' : IsBdryEdge R (a + dir k) a' ↔ (tileA a' (k + 3) ∈ R ↔ tileA a' (k + 4) ∉ R) := by
    have := bdry_radial R ha' (k + 4)
    rw [far_back, fin8_add_four_sub] at this
    exact ⟨fun h => this.1 h.symm, fun h => (this.2 h).symm⟩
  have eB : IsBdryEdge R (a + dir k) (a + dir (k + 1)) ↔
      (tileA a k ∈ R ↔ tileA a' (k + 3) ∉ R) := by
    have := bdry_outer R ha k
    rw [(oA_even hk).1, (oA_even hk).2, ← add_assoc] at this
    exact this
  have eB' : IsBdryEdge R (a + dir k) (a + dir (k - 1)) ↔
      (tileA a (k - 1) ∈ R ↔ tileA a' (k + 4) ∉ R) := by
    have := bdry_outer R ha (k - 1)
    rw [(oA_odd hk).1, (oA_odd hk).2, ← add_assoc, sub_add_cancel] at this
    exact ⟨fun h => this.1 h.symm, fun h => (this.2 h).symm⟩
  obtain ⟨⟨q, hq⟩, hno⟩ := hcorner
  have hsome : ((decide (tileA a (k - 1) ∈ R) != decide (tileA a k ∈ R)) ||
      (decide (tileA a k ∈ R) != decide (tileA a' (k + 3) ∈ R)) ||
      (decide (tileA a' (k + 3) ∈ R) != decide (tileA a' (k + 4) ∈ R)) ||
      (decide (tileA a' (k + 4) ∈ R) != decide (tileA a (k - 1) ∈ R))) = true := by
    obtain ⟨hqne, t, ⟨_, h1, h2⟩, _⟩ := id hq
    rcases C_nbrs ha hk (isStep_of_mem h1 h2 hqne) with e | e | e | e <;> rw [e] at hq
    · have := eA.1 hq
      by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a k ∈ R <;> simp_all
    · have := eA'.1 hq
      by_cases h1 : tileA a' (k + 3) ∈ R <;> by_cases h2 : tileA a' (k + 4) ∈ R <;> simp_all
    · have := eB.1 hq
      by_cases h1 : tileA a k ∈ R <;> by_cases h2 : tileA a' (k + 3) ∈ R <;> simp_all
    · have := eB'.1 hq
      by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a' (k + 4) ∈ R <;> simp_all
  have hopp1 : ((decide (tileA a (k - 1) ∈ R) != decide (tileA a k ∈ R)) &&
      (decide (tileA a' (k + 3) ∈ R) != decide (tileA a' (k + 4) ∈ R))) = false := by
    by_contra hcon
    apply hno
    refine ⟨dir k, ?_, ?_⟩
    · rw [show a + dir k + dir k = a' from rfl]
      apply eA'.2
      by_cases h1 : tileA a' (k + 3) ∈ R <;> by_cases h2 : tileA a' (k + 4) ∈ R <;> simp_all
    · rw [add_sub_cancel_right]
      apply eA.2
      by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a k ∈ R <;> simp_all
  have hopp2 : ((decide (tileA a k ∈ R) != decide (tileA a' (k + 3) ∈ R)) &&
      (decide (tileA a' (k + 4) ∈ R) != decide (tileA a (k - 1) ∈ R))) = false := by
    by_contra hcon
    apply hno
    refine ⟨dir (k + 2), ?_, ?_⟩
    · rw [add_assoc, dir_plus hk]
      apply eB.2
      by_cases h1 : tileA a k ∈ R <;> by_cases h2 : tileA a' (k + 3) ∈ R <;> simp_all
    · rw [add_sub_assoc, dir_minus hk]
      apply eB'.2
      by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a' (k + 4) ∈ R <;> simp_all
  have hin' : (decide (tileA a (k - 1) ∈ R) || decide (tileA a k ∈ R) ||
      decide (tileA a' (k + 3) ∈ R) || decide (tileA a' (k + 4) ∈ R)) = true := by
    obtain ⟨t, ht, hct⟩ := hin
    rcases (mem_C ha k hk t).1 hct with e | e | e | e <;> subst e <;> simp [ht, ha'def]
  have := C_local _ _ _ _ hin' hsome hopp1 hopp2
  unfold nearK fb
  rw [fin8_add_four_sub]
  exact this

end Sources
end UnilluminableRooms
