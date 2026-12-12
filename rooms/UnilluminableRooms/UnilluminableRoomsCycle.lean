import UnilluminableRooms.UnilluminableRoomsSearch

/-!
# Unilluminable rooms: the boundary cycle of a room

For a finite set `R` of tiles whose boundary edges are the consecutive pairs of an injective
cyclic sequence `v : Fin (n+3) → Pt`, we show:

* consecutive vertices are joined by tile edges, and no vertex is an interior point;
* the corners of `R` are exactly the vertices at which the sequence turns, so `numSides R` is
  the number of turns;
* the posts condition forces a turn at every B- or C-point of the cycle;
* the column parity fill: a tile lies in `R` iff an odd number of boundary edges lie above it
  in its column.
-/

namespace UnilluminableRooms

section Cycle

variable {R : Finset Tile} {n : ℕ} {v : Fin (n + 3) → Pt}

/-- The hypotheses of `BoundaryIsSimpleCycle` for a fixed sequence. -/
structure IsBdryCycle (R : Finset Tile) (v : Fin (n + 3) → Pt) : Prop where
  inj : Function.Injective v
  bd : ∀ p q : Pt, IsBdryEdge R p q ↔ ∃ i, (v i = p ∧ v (i + 1) = q) ∨ (v i = q ∧ v (i + 1) = p)

variable (hc : IsBdryCycle R v)
include hc

theorem IsBdryCycle.bdry_succ (k : Fin (n + 3)) : IsBdryEdge R (v k) (v (k + 1)) :=
  (hc.bd _ _).2 ⟨k, Or.inl ⟨rfl, rfl⟩⟩

theorem IsBdryCycle.isStep (k : Fin (n + 3)) : IsStep (v k) (v (k + 1)) := by
  obtain ⟨hne, t, ⟨_, h1, h2⟩, _⟩ := hc.bdry_succ k
  exact isStep_of_mem h1 h2 hne

theorem IsBdryCycle.inRoom (k : Fin (n + 3)) : InRoom R (v k) := by
  obtain ⟨_, t, ⟨ht, h1, _⟩, _⟩ := hc.bdry_succ k
  exact ⟨t, ht, h1⟩

theorem IsBdryCycle.not_interior (k : Fin (n + 3)) : ¬ IsInteriorPt R (v k) := by
  intro hint
  obtain ⟨hne, t, ⟨ht, h1, h2⟩, huniq⟩ := hc.bdry_succ k
  obtain ⟨t', ht', h1', h2'⟩ := exists_other_tile h1 h2 hne
  exact ht' (huniq t' ⟨hint t' h1', h1', h2'⟩)

theorem IsBdryCycle.nbrs (k : Fin (n + 3)) (q : Pt) :
    IsBdryEdge R (v k) q ↔ q = v (k + 1) ∨ q = v (k - 1) := by
  rw [hc.bd]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := hc.inj h1; subst this; exact Or.inl h2.symm
    · have := hc.inj h2
      have hi : i = k - 1 := by rw [← this]; simp
      subst hi; exact Or.inr h1.symm
  · rintro (rfl | rfl)
    · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k - 1, Or.inr ⟨rfl, by simp⟩⟩

/-- The corners are the vertices at which the cycle turns. -/
theorem IsBdryCycle.corner_iff (p : Pt) :
    IsCorner R p ↔ ∃ k, p = v k ∧ v (k + 1) - v k ≠ v k - v (k - 1) := by
  constructor
  · rintro ⟨⟨q, hq⟩, hns⟩
    obtain ⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (hc.bd p q).1 hq
    · refine ⟨i, h1.symm, fun heq => hns ⟨v (i + 1) - v i, ?_, ?_⟩⟩
      · rw [← h1, add_sub_cancel]; exact hc.bdry_succ i
      · rw [← h1]
        have : v i - (v (i + 1) - v i) = v (i - 1) := by rw [heq]; abel
        rw [this, hc.nbrs]; exact Or.inr rfl
    · refine ⟨i + 1, h2.symm, fun heq => hns ⟨v (i + 1 + 1) - v (i + 1), ?_, ?_⟩⟩
      · rw [← h2, add_sub_cancel]; exact hc.bdry_succ (i + 1)
      · rw [← h2]
        have : v (i + 1) - (v (i + 1 + 1) - v (i + 1)) = v (i + 1 - 1) := by rw [heq]; abel
        rw [this, hc.nbrs]; exact Or.inr rfl
  · rintro ⟨k, rfl, hturn⟩
    refine ⟨⟨v (k + 1), hc.bdry_succ k⟩, ?_⟩
    rintro ⟨w, hw1, hw2⟩
    have hw0 : w ≠ 0 := by
      intro h0; subst h0; exact hw1.1 (by simp)
    rw [hc.nbrs] at hw1 hw2
    have hww : ∀ a : Pt, a + w = a - w → False := by
      intro a h
      apply hw0
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] at e1 e2
      ext <;> simp <;> omega
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hww _ (h1.trans h2.symm)
    · apply hturn
      rw [← h1, ← h2]; abel
    · apply hturn
      rw [← h1, ← h2]; abel
    · exact hww _ (h1.trans h2.symm)

/-- Under the posts condition, the cycle turns at every B- or C-point. -/
theorem IsBdryCycle.turn_of_posts {P : Finset Pt} (hP : IsPostSet R P) (k : Fin (n + 3))
    (hk : ¬ IsAPoint (v k)) : v (k + 1) - v k ≠ v k - v (k - 1) := by
  have hnot : v k ∉ P := fun h => hc.not_interior k (hP.1 _ h).2
  obtain ⟨j, hj, hturn⟩ := (hc.corner_iff (v k)).1 (hP.2 _ hk (hc.inRoom k) hnot)
  rw [hc.inj hj]; exact hturn

/-- The number of sides is the number of turns of the cycle. -/
theorem IsBdryCycle.numSides_eq :
    numSides R = ((Finset.univ.filter fun k : Fin (n + 3) =>
      v (k + 1) - v k ≠ v k - v (k - 1)).card : ℕ∞) := by
  unfold numSides
  have : {p : Pt | IsCorner R p} =
      v '' ↑(Finset.univ.filter fun k : Fin (n + 3) => v (k + 1) - v k ≠ v k - v (k - 1)) := by
    ext p
    rw [Set.mem_ofPred_eq, hc.corner_iff]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl, h⟩; exact ⟨k, h, rfl⟩
    · rintro ⟨k, h, rfl⟩; exact ⟨k, rfl, h⟩
  rw [this, hc.inj.encard_image, Set.encard_coe_eq_coe_finsetCard]

end Cycle

/-! ### Sequences indexed by `ℕ` -/

/-- Number of edges `w m, w (m+1)` (`m < b`) in column `i` at heights `≥ h`. -/
def cntN (w : ℕ → Pt) (b : ℕ) (i h : ℤ) : ℕ :=
  ((Finset.range b).filter (fun m => keyGEB (stepKey (w m) (w (m + 1))) i h = true)).card

theorem keyGEB_some (a c i h : ℤ) : keyGEB (some (a, c)) i h = true ↔ a = i ∧ h ≤ c := by
  simp [keyGEB]

theorem keyGEB_none (i h : ℤ) : keyGEB none i h = false := rfl

theorem IsBdryEdge.symm {R : Finset Tile} {p q : Pt} (h : IsBdryEdge R p q) : IsBdryEdge R q p := by
  obtain ⟨hne, t, ⟨ht, h1, h2⟩, hu⟩ := h
  exact ⟨fun e => hne e.symm, t, ⟨ht, h2, h1⟩, fun t' ⟨a, b, c⟩ => hu t' ⟨a, c, b⟩⟩

/-- The edge between heights `h` and `h+1` of column `i` is a boundary edge iff exactly one of
the two tiles lies in `R`. -/
theorem bdry_edgeAt_iff (R : Finset Tile) (i h : ℤ) :
    IsBdryEdge R (edgeAt i h).1 (edgeAt i h).2 ↔ (tileAt i h ∈ R ↔ tileAt i (h + 1) ∉ R) := by
  have hs := edgeAt_step i h
  have hk := edgeAt_key i h
  have hmem := mem_both_iff_of_key hs hk
  have hne := tileAt_ne_succ i h
  constructor
  · rintro ⟨_, t, ⟨ht, h1, h2⟩, hu⟩
    rcases (hmem t).1 ⟨h1, h2⟩ with rfl | rfl
    · constructor
      · intro _ h'
        exact hne (hu _ ⟨h', (hmem _).2 (Or.inr rfl)⟩).symm
      · intro _; exact ht
    · constructor
      · intro h' _; exact hne (hu _ ⟨h', (hmem _).2 (Or.inl rfl)⟩)
      · intro h'; exact absurd ht h'
  · intro hx
    refine ⟨isStep_ne hs, ?_⟩
    by_cases h0 : tileAt i h ∈ R
    · refine ⟨tileAt i h, ⟨h0, (hmem _).2 (Or.inl rfl)⟩, fun t ⟨ht, h1, h2⟩ => ?_⟩
      rcases (hmem t).1 ⟨h1, h2⟩ with rfl | rfl
      · rfl
      · exact absurd ht (hx.1 h0)
    · have h1 : tileAt i (h + 1) ∈ R := by
        by_contra h1; exact h0 (hx.2 h1)
      refine ⟨tileAt i (h + 1), ⟨h1, (hmem _).2 (Or.inr rfl)⟩, fun t ⟨ht, a, b⟩ => ?_⟩
      rcases (hmem t).1 ⟨a, b⟩ with rfl | rfl
      · exact absurd ht h0
      · rfl

/-! ### Indices modulo `n + 3` -/

/-- Index `m mod (n+3)`. -/
def fm (n m : ℕ) : Fin (n + 3) := ⟨m % (n + 3), Nat.mod_lt _ (by omega)⟩

theorem fm_succ (n m : ℕ) : fm n (m + 1) = fm n m + 1 := by
  ext; simp [fm, Fin.val_add, Nat.add_mod]

theorem fm_val {n : ℕ} (k : Fin (n + 3)) : fm n k.val = k := by
  ext; simp [fm, Nat.mod_eq_of_lt k.isLt]

theorem fm_per (n m : ℕ) : fm n (m + (n + 3)) = fm n m := by
  ext; simp [fm]

theorem fm_pred (n m : ℕ) (hm : 1 ≤ m) : fm n (m - 1) = fm n m - 1 := by
  have : fm n m = fm n (m - 1) + 1 := by rw [← fm_succ]; congr 1; omega
  rw [this]; simp

theorem fm_eq_iff {n a c : ℕ} : fm n a = fm n c ↔ a % (n + 3) = c % (n + 3) := by
  simp [fm, Fin.ext_iff]

section Fill

variable {R : Finset Tile} {n : ℕ} {v : Fin (n + 3) → Pt} (hc : IsBdryCycle R v)
include hc

/-- The cycle as a periodic sequence indexed by `ℕ`. -/
def seqOf (v : Fin (n + 3) → Pt) (m : ℕ) : Pt := v (fm n m)

omit hc in
theorem seqOf_succ (m : ℕ) : seqOf v (m + 1) = v (fm n m + 1) := by
  simp [seqOf, fm_succ]

omit hc in
theorem seqOf_val (k : Fin (n + 3)) : seqOf v k.val = v k := by
  simp [seqOf, fm_val]

omit hc in
theorem seqOf_per (m : ℕ) : seqOf v (m + (n + 3)) = seqOf v m := by
  simp [seqOf, fm_per]


theorem seqOf_inj {a c : ℕ} (ha : a < n + 3) (hc' : c < n + 3) (h : seqOf v a = seqOf v c) :
    a = c := by
  have := fm_eq_iff.1 (hc.inj h)
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc'] at this

theorem seqOf_isStep (m : ℕ) : IsStep (seqOf v m) (seqOf v (m + 1)) := by
  rw [seqOf_succ]; exact hc.isStep _

/-- Boundary edges of column `i` correspond to steps of the cycle with key `(i, h)`. -/
theorem key_iff (i h : ℤ) :
    (∃ m < n + 3, stepKey (seqOf v m) (seqOf v (m + 1)) = some (i, h)) ↔
      (tileAt i h ∈ R ↔ tileAt i (h + 1) ∉ R) := by
  rw [← bdry_edgeAt_iff]
  constructor
  · rintro ⟨m, _, hm⟩
    rcases eq_edgeAt_of_key (seqOf_isStep hc m) hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, seqOf_succ]; exact hc.bdry_succ _
    · rw [← h1, ← h2, seqOf_succ]; exact (hc.bdry_succ _).symm
  · intro hb
    obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hc.bd _ _).1 hb
    · refine ⟨k.val, k.isLt, ?_⟩
      rw [seqOf_succ, fm_val, seqOf_val, h1, h2]; exact edgeAt_key i h
    · refine ⟨k.val, k.isLt, ?_⟩
      rw [seqOf_succ, fm_val, seqOf_val, h1, h2, stepKey_symm]; exact edgeAt_key i h

/-- No two distinct steps of the cycle are the same edge reversed. -/
theorem no_reverse {a c : ℕ} (ha : a < n + 3) (hc' : c < n + 3)
    (e1 : seqOf v a = seqOf v (c + 1)) (e2 : seqOf v (a + 1) = seqOf v c) : False := by
  have g1 := fm_eq_iff.1 (hc.inj e1)
  have g2 := fm_eq_iff.1 (hc.inj e2)
  rw [Nat.mod_eq_of_lt ha] at g1
  rw [Nat.mod_eq_of_lt hc'] at g2
  rcases Nat.lt_or_ge (c + 1) (n + 3) with h | h
  · rw [Nat.mod_eq_of_lt h] at g1
    subst g1
    rcases Nat.lt_or_ge (c + 1 + 1) (n + 3) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at g2; omega
    · have : c + 1 + 1 = n + 3 := by omega
      rw [this, Nat.mod_self] at g2; omega
  · have : c + 1 = n + 3 := by omega
    rw [this, Nat.mod_self] at g1
    subst g1
    rw [Nat.mod_eq_of_lt (by omega)] at g2; omega

/-- At most one step of the cycle has a given key. -/
theorem key_unique {i h : ℤ} {a c : ℕ} (ha : a < n + 3) (hc' : c < n + 3)
    (h1 : stepKey (seqOf v a) (seqOf v (a + 1)) = some (i, h))
    (h2 : stepKey (seqOf v c) (seqOf v (c + 1)) = some (i, h)) : a = c := by
  rcases eq_edgeAt_of_key (seqOf_isStep hc a) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
  rcases eq_edgeAt_of_key (seqOf_isStep hc c) h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact seqOf_inj hc ha hc' (e1.trans f1.symm)
  · exact (no_reverse hc ha hc' (e1.trans f2.symm) (e2.trans f1.symm)).elim
  · exact (no_reverse hc ha hc' (e1.trans f2.symm) (e2.trans f1.symm)).elim
  · exact seqOf_inj hc ha hc' (e1.trans f1.symm)

omit hc in
theorem height_tileAt (i h : ℤ) : height (tileAt i h) = h := by
  unfold height tileAt
  by_cases h1 : h % 2 = 1 <;> simp [h1] <;> omega

/-- One step down a column: the count grows by one exactly at a boundary edge. -/
theorem cnt_step (i h : ℤ) :
    cntN (seqOf v) (n + 3) i h = cntN (seqOf v) (n + 3) i (h + 1) +
      (if ∃ m < n + 3, stepKey (seqOf v m) (seqOf v (m + 1)) = some (i, h) then 1 else 0) := by
  unfold cntN
  set key := fun m => stepKey (seqOf v m) (seqOf v (m + 1)) with hkey
  have hsplit : (Finset.range (n + 3)).filter (fun m => keyGEB (key m) i h = true) =
      (Finset.range (n + 3)).filter (fun m => keyGEB (key m) i (h + 1) = true) ∪
      (Finset.range (n + 3)).filter (fun m => key m = some (i, h)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    rcases hm : key m with _ | ⟨a, c⟩
    · simp [keyGEB]
    · simp only [keyGEB_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hm', rfl, hc'⟩
        rcases lt_or_eq_of_le hc' with h' | h'
        · exact Or.inl ⟨hm', rfl, by omega⟩
        · exact Or.inr ⟨hm', rfl, h'.symm⟩
      · rintro (⟨hm', rfl, hc'⟩ | ⟨hm', rfl, rfl⟩)
        · exact ⟨hm', rfl, by omega⟩
        · exact ⟨hm', rfl, le_rfl⟩
  have hdisj : Disjoint ((Finset.range (n + 3)).filter (fun m => keyGEB (key m) i (h + 1) = true))
      ((Finset.range (n + 3)).filter (fun m => key m = some (i, h))) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    rw [h2, keyGEB_some] at h1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hex
  · obtain ⟨m, hm, hk⟩ := hex
    rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext m'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hm', hk'⟩; exact key_unique hc hm' hm hk' hk
    · rintro rfl; exact ⟨hm, hk⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hk
    exact hex ⟨m, Finset.mem_range.1 hm, hk⟩

/-- Above all tiles of `R` and all edges of the cycle. -/
theorem exists_top (i : ℤ) : ∃ H : ℤ, ∀ h, H ≤ h →
    tileAt i h ∉ R ∧ cntN (seqOf v) (n + 3) i h = 0 := by
  obtain ⟨M1, hM1⟩ := (R.image height).exists_le
  obtain ⟨M2, hM2⟩ := ((Finset.range (n + 3)).image (fun m =>
    match stepKey (seqOf v m) (seqOf v (m + 1)) with
    | some k => k.2
    | none => 0)).exists_le
  refine ⟨max M1 M2 + 1, fun h hh => ⟨fun hmem => ?_, ?_⟩⟩
  · have := hM1 _ (Finset.mem_image_of_mem height hmem)
    rw [height_tileAt] at this
    omega
  · unfold cntN
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hk
    have := hM2 _ (Finset.mem_image_of_mem _ hm)
    revert hk this
    rcases stepKey (seqOf v m) (seqOf v (m + 1)) with _ | ⟨a, c⟩
    · simp [keyGEB]
    · simp only [keyGEB_some]; omega

/-- **Column parity fill.**  A tile lies in `R` iff the number of boundary edges above it in its
column is odd. -/
theorem mem_iff_odd (t : Tile) : t ∈ R ↔ cntN (seqOf v) (n + 3) t.i (height t) % 2 = 1 := by
  obtain ⟨H, hH⟩ := exists_top hc t.i
  have key : ∀ d : ℕ, tileAt t.i (H - d) ∈ R ↔ cntN (seqOf v) (n + 3) t.i (H - d) % 2 = 1 := by
    intro d
    induction d with
    | zero => simp only [Nat.cast_zero, sub_zero]; simp [(hH H le_rfl).1, (hH H le_rfl).2]
    | succ d ih =>
      have e : H - ((d + 1 : ℕ) : ℤ) + 1 = H - d := by push_cast; ring
      have hs := cnt_step hc t.i (H - ((d + 1 : ℕ) : ℤ))
      have hk := key_iff hc t.i (H - ((d + 1 : ℕ) : ℤ))
      rw [e] at hs hk
      rw [hs]
      by_cases hex : ∃ m < n + 3,
          stepKey (seqOf v m) (seqOf v (m + 1)) = some (t.i, H - ((d + 1 : ℕ) : ℤ))
      · rw [if_pos hex]
        have := hk.1 hex
        by_cases ha : tileAt t.i (H - d) ∈ R
        · have hb := ih.1 ha
          constructor
          · intro hm; exact absurd ha (this.1 hm)
          · intro hodd; omega
        · have hb : ¬ cntN (seqOf v) (n + 3) t.i (H - d) % 2 = 1 := fun x => ha (ih.2 x)
          constructor
          · intro _; omega
          · intro _; by_contra hm; exact hm (this.2 ha)
      · rw [if_neg hex, add_zero]
        have := fun x => hex (hk.2 x)
        by_cases ha : tileAt t.i (H - d) ∈ R
        · constructor
          · intro _; exact ih.1 ha
          · intro _; by_contra hm; exact this ⟨fun h1 => absurd h1 hm, fun h2 => absurd ha h2⟩
        · constructor
          · intro hm; exact absurd ⟨fun _ => ha, fun h2 => hm⟩ this
          · intro hodd; exact absurd (ih.2 hodd) ha
  by_cases hle : H ≤ height t
  · have := hH _ hle
    rw [tileAt_height] at this
    simp [this.1, this.2]
  · have h1 := key (H - height t).toNat
    have e : H - (((H - height t).toNat : ℕ) : ℤ) = height t := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [e, tileAt_height] at h1
    exact h1

end Fill

end UnilluminableRooms
