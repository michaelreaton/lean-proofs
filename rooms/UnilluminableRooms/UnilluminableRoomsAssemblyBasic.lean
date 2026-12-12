import UnilluminableRooms.UnilluminableRoomsAssemblyStatement
import UnilluminableRooms.UnilluminableRoomsTiles

/-!
# Graphs of assemblies: tiles around a lattice point

The tiles of `T` at a lattice point `p` in cyclic order (`secP p k`, eight sectors, when `p` is
an A- or a B-point; `secC p k`, four sectors, when `p` is a C-point), the two tiles on either
side of an edge at `p`, and the reading of boundary edges, corners and interior points off the
bit pattern `k ↦ (sector k ∈ R)`.
-/

namespace UnilluminableRooms
namespace Assembly

/-- The four unit directions, counterclockwise from east. -/
def d4 : Fin 4 → Pt := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The eight directions of tile edges at an A- or B-point, counterclockwise from east. -/
def d8 : Fin 8 → Pt := ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

/-- The tile in sector `k` at a point `p` with `p.1 + p.2` even: the triangle with vertices
`p`, `p + d8 k`, `p + d8 (k + 1)`. -/
def secP (p : Pt) : Fin 8 → Tile := ![⟨p.1, p.2, false⟩, ⟨p.1, p.2, true⟩, ⟨p.1 - 1, p.2, true⟩,
  ⟨p.1 - 1, p.2, false⟩, ⟨p.1 - 1, p.2 - 1, true⟩, ⟨p.1 - 1, p.2 - 1, false⟩,
  ⟨p.1, p.2 - 1, false⟩, ⟨p.1, p.2 - 1, true⟩]

/-- The tile in sector `k` at a C-point `p`: the triangle `p`, `p + d4 k`, `p + d4 (k + 1)`. -/
def secC (p : Pt) : Fin 4 → Tile := ![⟨p.1, p.2, false⟩, ⟨p.1 - 1, p.2, false⟩,
  ⟨p.1 - 1, p.2 - 1, true⟩, ⟨p.1, p.2 - 1, true⟩]

theorem isA_iff (p : Pt) : IsAPoint p ↔ p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  unfold IsAPoint; simp only [Int.even_iff]

theorem isB_iff (p : Pt) : IsBPoint p ↔ p.1 % 2 = 1 ∧ p.2 % 2 = 1 := by
  unfold IsBPoint; simp only [Int.odd_iff]

theorem isC_iff (p : Pt) : IsCPoint p ↔ (p.1 + p.2) % 2 = 1 := by
  unfold IsCPoint; rw [isA_iff, isB_iff]; omega

theorem mem_secP {p : Pt} (hp : (p.1 + p.2) % 2 = 0) (k : Fin 8) (q : Pt) :
    q ∈ (secP p k).verts ↔ q = p ∨ q = p + d8 k ∨ q = p + d8 (k + 1) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [mem_verts_iff]
  fin_cases k <;> simp only [secP, d8, MemLin, Prod.mk.injEq] <;> simp <;> omega

theorem mem_secC {p : Pt} (hp : (p.1 + p.2) % 2 = 1) (k : Fin 4) (q : Pt) :
    q ∈ (secC p k).verts ↔ q = p ∨ q = p + d4 k ∨ q = p + d4 (k + 1) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [mem_verts_iff]
  fin_cases k <;> simp only [secC, d4, MemLin, Prod.mk.injEq] <;> simp <;> omega

theorem mem_verts_P {p : Pt} (hp : (p.1 + p.2) % 2 = 0) (t : Tile) :
    p ∈ t.verts ↔ ∃ k, t = secP p k := by
  constructor
  · intro h
    have hc := mem_cand_of_mem_verts h
    obtain ⟨x, y⟩ := p
    simp only [cand, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨5, rfl⟩, ⟨4, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨k, rfl⟩
    exact (mem_secP hp k p).2 (Or.inl rfl)

theorem mem_verts_C {p : Pt} (hp : (p.1 + p.2) % 2 = 1) (t : Tile) :
    p ∈ t.verts ↔ ∃ k, t = secC p k := by
  constructor
  · intro h
    have hc := mem_cand_of_mem_verts h
    have h' := h
    rw [mem_verts_iff'] at h'
    obtain ⟨x, y⟩ := p
    simp only at hp
    simp only [cand, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [MemLin, ite_true, ite_false, Bool.false_eq_true] at h'
    · omega
    · exact ⟨2, rfl⟩
    · omega
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · omega
    · exact ⟨0, rfl⟩
    · omega
  · rintro ⟨k, rfl⟩
    exact (mem_secC hp k p).2 (Or.inl rfl)

theorem secP_inj (p : Pt) {k k' : Fin 8} (h : secP p k = secP p k') : k = k' := by
  obtain ⟨x, y⟩ := p
  fin_cases k <;> fin_cases k' <;> simp_all [secP, Tile.mk.injEq] <;> omega

theorem secC_inj (p : Pt) {k k' : Fin 4} (h : secC p k = secC p k') : k = k' := by
  obtain ⟨x, y⟩ := p
  fin_cases k <;> fin_cases k' <;> simp_all [secC, Tile.mk.injEq] <;> omega

/-- The tiles containing `p` and `p + d8 k` are the sectors `k - 1` and `k`. -/
theorem both_P {p : Pt} (hp : (p.1 + p.2) % 2 = 0) (k : Fin 8) (t : Tile) :
    (p ∈ t.verts ∧ p + d8 k ∈ t.verts) ↔ t = secP p (k - 1) ∨ t = secP p k := by
  rw [mem_verts_P hp]
  constructor
  · rintro ⟨⟨k', rfl⟩, h⟩
    rw [mem_secP hp] at h
    obtain ⟨x, y⟩ := p
    have : k' = k - 1 ∨ k' = k := by
      revert h; fin_cases k <;> fin_cases k' <;> simp [d8] <;> decide
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨_, rfl⟩, (mem_secP hp _ _).2 (Or.inr (Or.inr (by simp)))⟩
    · exact ⟨⟨_, rfl⟩, (mem_secP hp _ _).2 (Or.inr (Or.inl rfl))⟩

/-- The tiles containing the C-point `p` and `p + d4 k` are the sectors `k - 1` and `k`. -/
theorem both_C {p : Pt} (hp : (p.1 + p.2) % 2 = 1) (k : Fin 4) (t : Tile) :
    (p ∈ t.verts ∧ p + d4 k ∈ t.verts) ↔ t = secC p (k - 1) ∨ t = secC p k := by
  rw [mem_verts_C hp]
  constructor
  · rintro ⟨⟨k', rfl⟩, h⟩
    rw [mem_secC hp] at h
    obtain ⟨x, y⟩ := p
    have : k' = k - 1 ∨ k' = k := by
      revert h; fin_cases k <;> fin_cases k' <;> simp [d4] <;> decide
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨_, rfl⟩, (mem_secC hp _ _).2 (Or.inr (Or.inr (by simp)))⟩
    · exact ⟨⟨_, rfl⟩, (mem_secC hp _ _).2 (Or.inr (Or.inl rfl))⟩

/-- A boundary edge at a point with even coordinate sum goes along one of the eight
directions. -/
theorem step_P {p q : Pt} (hp : (p.1 + p.2) % 2 = 0) (h : IsStep p q) : ∃ k, q = p + d8 k := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b⟩ := q
  simp only [IsStep] at h
  have : (a - x, b - y) ∈ ({(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)} :
      Finset Pt) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
  rcases this with h | h | h | h | h | h | h | h
  exacts [⟨0, by simp [d8]; omega⟩, ⟨1, by simp [d8]; omega⟩, ⟨2, by simp [d8]; omega⟩,
    ⟨3, by simp [d8]; omega⟩, ⟨4, by simp [d8]; omega⟩, ⟨5, by simp [d8]; omega⟩,
    ⟨6, by simp [d8]; omega⟩, ⟨7, by simp [d8]; omega⟩]

theorem step_C {p q : Pt} (hp : (p.1 + p.2) % 2 = 1) (h : IsStep p q) : ∃ k, q = p + d4 k := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b⟩ := q
  simp only [IsStep] at h
  have : (a - x, b - y) ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Finset Pt) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
  rcases this with h | h | h | h
  exacts [⟨0, by simp [d4]; omega⟩, ⟨1, by simp [d4]; omega⟩, ⟨2, by simp [d4]; omega⟩,
    ⟨3, by simp [d4]; omega⟩]

/-! ### Fans: the bit pattern of a point -/

/-- The occupancy pattern of the eight sectors at `p`. -/
def bitsP (R : Finset Tile) (p : Pt) (k : Fin 8) : Bool := decide (secP p k ∈ R)

/-- The occupancy pattern of the four sectors at a C-point `p`. -/
def bitsC (R : Finset Tile) (p : Pt) (k : Fin 4) : Bool := decide (secC p k ∈ R)

/-- The edge in direction `k` separates two sectors of different occupancy. -/
def trP (b : Fin 8 → Bool) (k : Fin 8) : Bool := b (k - 1) != b k

def trC (b : Fin 4 → Bool) (k : Fin 4) : Bool := b (k - 1) != b k

theorem bdry_iff_two (R : Finset Tile) {p q : Pt} {t₁ t₂ : Tile} (hpq : p ≠ q) (h₁₂ : t₁ ≠ t₂)
    (hb : ∀ t, (p ∈ t.verts ∧ q ∈ t.verts) ↔ t = t₁ ∨ t = t₂) :
    IsBdryEdge R p q ↔ (decide (t₁ ∈ R) != decide (t₂ ∈ R)) = true := by
  unfold IsBdryEdge
  constructor
  · rintro ⟨-, t, ⟨ht, hp, hq⟩, huniq⟩
    rcases (hb t).1 ⟨hp, hq⟩ with rfl | rfl
    · by_cases h2 : t₂ ∈ R
      · exact absurd (huniq t₂ ⟨h2, (hb t₂).2 (Or.inr rfl)⟩) (Ne.symm h₁₂)
      · simp [ht, h2]
    · by_cases h1 : t₁ ∈ R
      · exact absurd (huniq t₁ ⟨h1, (hb t₁).2 (Or.inl rfl)⟩) h₁₂
      · simp [ht, h1]
  · intro h
    refine ⟨hpq, ?_⟩
    by_cases h1 : t₁ ∈ R
    · have h2 : t₂ ∉ R := by simpa [h1] using h
      refine ⟨t₁, ⟨h1, (hb t₁).2 (Or.inl rfl)⟩, ?_⟩
      rintro t ⟨ht, htv⟩
      rcases (hb t).1 htv with rfl | rfl
      · rfl
      · exact absurd ht h2
    · have h2 : t₂ ∈ R := by simpa [h1] using h
      refine ⟨t₂, ⟨h2, (hb t₂).2 (Or.inr rfl)⟩, ?_⟩
      rintro t ⟨ht, htv⟩
      rcases (hb t).1 htv with rfl | rfl
      · exact absurd ht h1
      · rfl

theorem d8_ne_zero (k : Fin 8) : d8 k ≠ 0 := by
  fin_cases k <;> simp [d8]

theorem d4_ne_zero (k : Fin 4) : d4 k ≠ 0 := by
  fin_cases k <;> simp [d4]

theorem bdry_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) (k : Fin 8) :
    IsBdryEdge R p (p + d8 k) ↔ trP (bitsP R p) k = true := by
  have hne : p ≠ p + d8 k := by
    intro h; apply d8_ne_zero k; have := congrArg (· - p) h; simp at this; exact this.symm
  have h12 : secP p (k - 1) ≠ secP p k := by
    intro h; have := secP_inj p h; simp at this
  exact bdry_iff_two R hne h12 (both_P hp k)

theorem bdry_C (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 1) (k : Fin 4) :
    IsBdryEdge R p (p + d4 k) ↔ trC (bitsC R p) k = true := by
  have hne : p ≠ p + d4 k := by
    intro h; apply d4_ne_zero k; have := congrArg (· - p) h; simp at this; exact this.symm
  have h12 : secC p (k - 1) ≠ secC p k := by
    intro h; have := secC_inj p h; simp at this
  exact bdry_iff_two R hne h12 (both_C hp k)

theorem bdry_step {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) : IsStep p q := by
  obtain ⟨hne, t, ⟨_, h1, h2⟩, _⟩ := h
  exact isStep_of_mem h1 h2 hne

theorem d8_inj {k k' : Fin 8} (h : d8 k = d8 k') : k = k' := by
  revert k k'; decide

theorem d4_inj {k k' : Fin 4} (h : d4 k = d4 k') : k = k' := by
  revert k k'; decide

theorem d8_add_four (k : Fin 8) : d8 (k + 4) = - d8 k := by
  fin_cases k <;> rfl

theorem d4_add_two (k : Fin 4) : d4 (k + 2) = - d4 k := by
  fin_cases k <;> rfl

/-- Boolean corner test at an even-sum point. -/
def cornerP (b : Fin 8 → Bool) : Bool :=
  (List.finRange 8).any (trP b) && !(List.finRange 8).any fun k => trP b k && trP b (k + 4)

def cornerC (b : Fin 4 → Bool) : Bool :=
  (List.finRange 4).any (trC b) && !(List.finRange 4).any fun k => trC b k && trC b (k + 2)

theorem cornerP_iff (b : Fin 8 → Bool) : cornerP b = true ↔
    (∃ k, trP b k = true) ∧ ¬ ∃ k, trP b k = true ∧ trP b (k + 4) = true := by
  simp [cornerP, List.any_eq_true]

theorem cornerC_iff (b : Fin 4 → Bool) : cornerC b = true ↔
    (∃ k, trC b k = true) ∧ ¬ ∃ k, trC b k = true ∧ trC b (k + 2) = true := by
  simp [cornerC, List.any_eq_true]

theorem corner_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) :
    IsCorner R p ↔ cornerP (bitsP R p) = true := by
  rw [cornerP_iff]
  constructor
  · rintro ⟨⟨q, hq⟩, hno⟩
    obtain ⟨k, rfl⟩ := step_P hp (bdry_step hq)
    refine ⟨⟨k, (bdry_P R hp k).1 hq⟩, ?_⟩
    rintro ⟨k', h1, h2⟩
    apply hno
    refine ⟨d8 k', (bdry_P R hp k').2 h1, ?_⟩
    rw [sub_eq_add_neg, ← d8_add_four]; exact (bdry_P R hp _).2 h2
  · rintro ⟨⟨k, hk⟩, hno⟩
    refine ⟨⟨_, (bdry_P R hp k).2 hk⟩, ?_⟩
    rintro ⟨w, h1, h2⟩
    obtain ⟨k₁, hk₁⟩ := step_P hp (bdry_step h1)
    have hw := add_left_cancel hk₁
    subst hw
    rw [sub_eq_add_neg, ← d8_add_four] at h2
    exact hno ⟨k₁, (bdry_P R hp k₁).1 h1, (bdry_P R hp _).1 h2⟩

theorem corner_C (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 1) :
    IsCorner R p ↔ cornerC (bitsC R p) = true := by
  rw [cornerC_iff]
  constructor
  · rintro ⟨⟨q, hq⟩, hno⟩
    obtain ⟨k, rfl⟩ := step_C hp (bdry_step hq)
    refine ⟨⟨k, (bdry_C R hp k).1 hq⟩, ?_⟩
    rintro ⟨k', h1, h2⟩
    apply hno
    refine ⟨d4 k', (bdry_C R hp k').2 h1, ?_⟩
    rw [sub_eq_add_neg, ← d4_add_two]; exact (bdry_C R hp _).2 h2
  · rintro ⟨⟨k, hk⟩, hno⟩
    refine ⟨⟨_, (bdry_C R hp k).2 hk⟩, ?_⟩
    rintro ⟨w, h1, h2⟩
    obtain ⟨k₁, hk₁⟩ := step_C hp (bdry_step h1)
    have hw := add_left_cancel hk₁
    subst hw
    rw [sub_eq_add_neg, ← d4_add_two] at h2
    exact hno ⟨k₁, (bdry_C R hp k₁).1 h1, (bdry_C R hp _).1 h2⟩

theorem interior_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) :
    IsInteriorPt R p ↔ ∀ k, bitsP R p k = true := by
  unfold IsInteriorPt bitsP
  simp only [decide_eq_true_eq]
  constructor
  · intro h k; exact h _ ((mem_verts_P hp _).2 ⟨k, rfl⟩)
  · intro h t ht; obtain ⟨k, rfl⟩ := (mem_verts_P hp t).1 ht; exact h k

theorem inRoom_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) :
    InRoom R p ↔ ∃ k, bitsP R p k = true := by
  unfold InRoom bitsP
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hpt⟩; obtain ⟨k, rfl⟩ := (mem_verts_P hp t).1 hpt; exact ⟨k, ht⟩
  · rintro ⟨k, hk⟩; exact ⟨_, hk, (mem_verts_P hp _).2 ⟨k, rfl⟩⟩

theorem inRoom_C (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 1) :
    InRoom R p ↔ ∃ k, bitsC R p k = true := by
  unfold InRoom bitsC
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hpt⟩; obtain ⟨k, rfl⟩ := (mem_verts_C hp t).1 hpt; exact ⟨k, ht⟩
  · rintro ⟨k, hk⟩; exact ⟨_, hk, (mem_verts_C hp _).2 ⟨k, rfl⟩⟩

/-- The set of boundary neighbours of `p` has as many elements as there are transitions. -/
theorem bdryNbrs_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) :
    {q | IsBdryEdge R p q} = (fun k => p + d8 k) '' {k | trP (bitsP R p) k = true} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := step_P hp (bdry_step h)
    exact ⟨k, (bdry_P R hp k).1 h, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact (bdry_P R hp k).2 hk

theorem bdryNbrs_C (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 1) :
    {q | IsBdryEdge R p q} = (fun k => p + d4 k) '' {k | trC (bitsC R p) k = true} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := step_C hp (bdry_step h)
    exact ⟨k, (bdry_C R hp k).1 h, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact (bdry_C R hp k).2 hk

/-- Number of transitions of a fan. -/
def ntrP (b : Fin 8 → Bool) : ℕ := ((List.finRange 8).filter (trP b)).length

def ntrC (b : Fin 4 → Bool) : ℕ := ((List.finRange 4).filter (trC b)).length

theorem ncard_bdry_P (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 0) :
    {q | IsBdryEdge R p q}.ncard = ntrP (bitsP R p) := by
  rw [bdryNbrs_P R hp, Set.ncard_image_of_injective _ (fun a b h => d8_inj (by simpa using h))]
  rw [ntrP, ← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
  rw [← Set.ncard_coe_finset]
  congr 1; ext k; simp

theorem ncard_bdry_C (R : Finset Tile) {p : Pt} (hp : (p.1 + p.2) % 2 = 1) :
    {q | IsBdryEdge R p q}.ncard = ntrC (bitsC R p) := by
  rw [bdryNbrs_C R hp, Set.ncard_image_of_injective _ (fun a b h => d4_inj (by simpa using h))]
  rw [ntrC, ← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
  rw [← Set.ncard_coe_finset]
  congr 1; ext k; simp

end Assembly
end UnilluminableRooms
