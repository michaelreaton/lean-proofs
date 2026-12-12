import UnilluminableRooms.UnilluminableRoomsSearchSound
import UnilluminableRooms.UnilluminableRoomsCycle

/-!
# Unilluminable rooms: from a room to a normalised walk

The boundary cycle of a room is rotated to start at its lexicographically least vertex and
translated by an even vector so that this vertex lies in `{0,1}²`.  The result satisfies `Good`,
and every source of the room becomes an A-point of the walk's bounding box all of whose tiles
have odd column count, which is what `srcCheck` counts.
-/

namespace UnilluminableRooms

/-! ### Periodic sums -/

theorem sum_range_shift (f : ℕ → ℕ) (b : ℕ) (hf : ∀ k, f (k + b) = f k) (m : ℕ) :
    ∑ k ∈ Finset.range b, f (k + m) = ∑ k ∈ Finset.range b, f k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := Finset.sum_range_succ' (fun k => f (k + m)) b
    have h2 := Finset.sum_range_succ (fun k => f (k + m)) b
    have h3 : f (b + m) = f (0 + m) := by rw [add_comm b m, hf, zero_add]
    simp only [show ∀ k, k + 1 + m = k + (m + 1) by intro k; ring] at h1
    omega

theorem cntN_eq_sum (w : ℕ → Pt) (b : ℕ) (i h : ℤ) :
    cntN w b i h = ∑ k ∈ Finset.range b,
      if keyGEB (stepKey (w k) (w (k + 1))) i h = true then 1 else 0 := by
  unfold cntN; rw [Finset.card_filter]

/-- Keys move with a translation of the walk. -/
theorem keyGEB_sub (p q c : Pt) (i h : ℤ) :
    keyGEB (stepKey (p - c) (q - c)) i h = keyGEB (stepKey p q) (i + c.1) (h + 2 * c.2) := by
  obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := q; obtain ⟨c1, c2⟩ := c
  simp only [stepKey, Prod.mk_sub_mk]
  by_cases h1 : x = x'
  · simp [h1, keyGEB]
  · have h1' : ¬ x - c1 = x' - c1 := by omega
    rw [if_neg h1, if_neg h1']
    by_cases h2 : y = y'
    · have h2' : y - c2 = y' - c2 := by omega
      rw [if_pos h2, if_pos h2', Bool.eq_iff_iff, keyGEB_some, keyGEB_some]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩
    · have h2' : ¬ y - c2 = y' - c2 := by omega
      rw [if_neg h2, if_neg h2', Bool.eq_iff_iff, keyGEB_some, keyGEB_some]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩

/-- Column counts of a rotated and translated periodic walk. -/
theorem cntN_shift (u : ℕ → Pt) (b m0 : ℕ) (c : Pt) (hu : ∀ k, u (k + b) = u k) (i h : ℤ) :
    cntN (fun k => u (k + m0) - c) b i h = cntN u b (i + c.1) (h + 2 * c.2) := by
  rw [cntN_eq_sum, cntN_eq_sum]
  simp only [keyGEB_sub, show ∀ k, k + 1 + m0 = k + m0 + 1 by intro k; ring]
  exact sum_range_shift (fun k => if keyGEB (stepKey (u k) (u (k + 1))) (i + c.1)
    (h + 2 * c.2) = true then 1 else 0) b (by intro k; simp only [show k + b + 1 = k + 1 + b by ring, hu]) m0

/-- Turn counts of a rotated and translated periodic walk. -/
theorem tsum_shift (u : ℕ → Pt) (b m0 : ℕ) (c : Pt) (hu : ∀ k, u (k + b) = u k) :
    tsum (fun k => u (k + m0) - c) 1 b = tsum u 1 b := by
  unfold tsum
  have e : ∀ k, TurnAt (fun k => u (k + m0) - c) (1 + k) ↔ TurnAt u (1 + k + m0) := by
    intro k
    unfold TurnAt
    simp only [sub_sub_sub_cancel_right, show 1 + k - 1 = k by omega,
      show 1 + k + m0 - 1 = k + m0 by omega, show 1 + k + 1 + m0 = 1 + k + m0 + 1 by ring]
  simp only [e]
  have := sum_range_shift (fun k => if TurnAt u (1 + k) then 1 else 0) b (by
    intro k
    have hT : TurnAt u (1 + k + b) ↔ TurnAt u (1 + k) := by
      unfold TurnAt
      rw [show 1 + k + b + 1 = (1 + k + 1) + b by ring, show 1 + k + b - 1 = k + b by omega, hu, hu,
        hu, show 1 + k - 1 = k by omega]
    simp only [show 1 + (k + b) = 1 + k + b by ring, hT]) m0
  simpa only [show ∀ k, 1 + (k + m0) = 1 + k + m0 by intro k; ring] using this

/-! ### Lists used by `srcCheck` -/

theorem countP_range (p : ℕ → Bool) (b : ℕ) :
    (List.range b).countP p = ((Finset.range b).filter (fun k => p k = true)).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p b = true
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]; simp [hp]
    · rw [if_neg hp]; simp [hp]

theorem pairsC_range (w : ℕ → Pt) (b : ℕ) (hb : 1 ≤ b) (hw : w b = w 0) :
    pairsC ((List.range b).map w) = (List.range b).map (fun k => (w k, w (k + 1))) := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  unfold pairsC
  have t1 : ((List.range (b + 1)).map w).tail = (List.range b).map (fun k => w (k + 1)) := by
    rw [List.range_succ_eq_map]; simp [Function.comp_def]
  have t2 : ((List.range (b + 1)).map w).take 1 = [w (b + 1)] := by
    rw [List.range_succ_eq_map, hw]; simp
  have t3 : (List.range (b + 1)).map (fun k => w (k + 1)) =
      (List.range b).map (fun k => w (k + 1)) ++ [w (b + 1)] := by
    rw [List.range_succ]; simp
  rw [t1, t2, ← t3, List.zip_map']

theorem colCntL_range (w : ℕ → Pt) (b : ℕ) (hb : 1 ≤ b) (hw : w b = w 0) (i h : ℤ) :
    colCntL (pairsC ((List.range b).map w)) i h = cntN w b i h := by
  unfold colCntL cntN
  rw [pairsC_range w b hb hw, List.countP_map, countP_range]
  rfl

theorem foldl_min_le (L : List Pt) : ∀ a, L.foldl (fun a q => min a q.1) a ≤ a ∧
    ∀ q ∈ L, L.foldl (fun a q => min a q.1) a ≤ q.1 := by
  induction L with
  | nil => intro a; simp
  | cons p L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a p.1)
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1.trans (min_le_right _ _)
    · exact h2 q hq

theorem foldl_max_ge (L : List Pt) : ∀ a, a ≤ L.foldl (fun a q => max a q.1) a ∧
    ∀ q ∈ L, q.1 ≤ L.foldl (fun a q => max a q.1) a := by
  induction L with
  | nil => intro a; simp
  | cons p L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a p.1)
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (le_max_right _ _).trans h1
    · exact h2 q hq

theorem foldl_min_le₂ (L : List Pt) : ∀ a, L.foldl (fun a q => min a q.2) a ≤ a ∧
    ∀ q ∈ L, L.foldl (fun a q => min a q.2) a ≤ q.2 := by
  induction L with
  | nil => intro a; simp
  | cons p L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a p.2)
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1.trans (min_le_right _ _)
    · exact h2 q hq

theorem foldl_max_ge₂ (L : List Pt) : ∀ a, a ≤ L.foldl (fun a q => max a q.2) a ∧
    ∀ q ∈ L, q.2 ≤ L.foldl (fun a q => max a q.2) a := by
  induction L with
  | nil => intro a; simp
  | cons p L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a p.2)
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (le_max_right _ _).trans h1
    · exact h2 q hq

theorem mem_intRange {lo hi x : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ intRange lo hi := by
  simp only [intRange]
  simp
  exact ⟨(x - lo).toNat, by omega, by omega⟩

theorem mem_boxA {x0 x1 y0 y1 : ℤ} {p : Pt} (hx : x0 ≤ p.1 ∧ p.1 ≤ x1) (hy : y0 ≤ p.2 ∧ p.2 ≤ y1)
    (hA : IsAPoint p) : p ∈ boxA x0 x1 y0 y1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨ha, hb⟩ := hA
  rw [Int.even_iff] at ha hb
  unfold boxA
  rw [List.mem_flatMap]
  refine ⟨x, List.mem_filter.2 ⟨mem_intRange hx.1 hx.2, by simpa using ha⟩, ?_⟩
  rw [List.mem_map]
  exact ⟨y, List.mem_filter.2 ⟨mem_intRange hy.1 hy.2, by simpa using hb⟩, rfl⟩

theorem two_le_length {α : Type*} {l : List α} {a c : α} (ha : a ∈ l) (hc : c ∈ l) (hne : a ≠ c) :
    2 ≤ l.length := by
  match l, ha, hc with
  | [x], ha, hc =>
    simp only [List.mem_singleton] at ha hc
    exact absurd (ha.trans hc.symm) hne
  | _ :: _ :: _, _, _ => simp

/-- `srcCheck` fails as soon as two distinct A-points of the box have all tiles odd. -/
theorem srcCheck_false {L : List Pt} {s₁ s₂ : Pt} (hne : s₁ ≠ s₂)
    (hbox : ∀ s ∈ [s₁, s₂], IsAPoint s ∧ (∃ q ∈ L, q.1 = s.1) ∧ (∃ q ∈ L, s.2 ≤ q.2) ∧
      (∃ q ∈ L, q.2 ≤ s.2) ∧ starOdd (pairsC L) s = true) :
    srcCheck L = false := by
  match L, hbox with
  | [], hbox => obtain ⟨_, ⟨q, hq, _⟩, _⟩ := hbox s₁ (by simp); simp at hq
  | p :: L', hbox =>
    unfold srcCheck
    simp only [decide_eq_false_iff_not, not_le]
    have hmem : ∀ s ∈ [s₁, s₂], s ∈ (boxA ((p :: L').foldl (fun a q => min a q.1) p.1)
        ((p :: L').foldl (fun a q => max a q.1) p.1) ((p :: L').foldl (fun a q => min a q.2) p.2)
        ((p :: L').foldl (fun a q => max a q.2) p.2)).filter (starOdd (pairsC (p :: L'))) := by
      intro s hs
      obtain ⟨hA, ⟨q1, hq1, e1⟩, ⟨q2, hq2, e2⟩, ⟨q3, hq3, e3⟩, hodd⟩ := hbox s hs
      refine List.mem_filter.2 ⟨mem_boxA ⟨?_, ?_⟩ ⟨?_, ?_⟩ hA, hodd⟩
      · rw [← e1]; exact (foldl_min_le _ _).2 _ hq1
      · rw [← e1]; exact (foldl_max_ge _ _).2 _ hq1
      · exact ((foldl_min_le₂ _ _).2 _ hq3).trans e3
      · exact e2.trans ((foldl_max_ge₂ _ _).2 _ hq2)
    have := two_le_length (hmem s₁ (by simp)) (hmem s₂ (by simp)) hne
    omega

/-! ### Translation by an even vector -/

theorem isStep_sub {p q : Pt} (a d : ℤ) (h : IsStep p q) :
    IsStep (p - (2 * a, 2 * d)) (q - (2 * a, 2 * d)) := by
  unfold IsStep at *
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

theorem isAPoint_sub (p : Pt) (a d : ℤ) : IsAPoint (p - (2 * a, 2 * d)) ↔ IsAPoint p := by
  unfold IsAPoint
  simp only [Prod.fst_sub, Prod.snd_sub, Int.even_iff]
  omega

theorem mem_verts_of_cand {p : Pt} (hp : (p.1 + p.2) % 2 = 0) {t : Tile} (ht : t ∈ cand p) :
    p ∈ t.verts := by
  obtain ⟨x, y⟩ := p
  simp only [cand, List.mem_cons, List.not_mem_nil, or_false] at ht
  rw [mem_verts_iff]
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MemLin] <;> omega

theorem cand_sub {p c : Pt} {t : Tile} (ht : t ∈ cand (p - c)) :
    (⟨t.i + c.1, t.j + c.2, t.upper⟩ : Tile) ∈ cand p ∧
      height ⟨t.i + c.1, t.j + c.2, t.upper⟩ = height t + 2 * c.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨c1, c2⟩ := c
  simp only [cand, Prod.mk_sub_mk, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> simp [cand, height] <;> omega

theorem edgeAt_high (i h : ℤ) : ((edgeAt i h).1.1 = i ∧ h ≤ 2 * (edgeAt i h).1.2) ∨
    ((edgeAt i h).2.1 = i ∧ h ≤ 2 * (edgeAt i h).2.2) := by
  unfold edgeAt; split_ifs <;> simp <;> omega

theorem edgeAt_low (i h : ℤ) : 2 * (edgeAt i h).1.2 ≤ h + 1 ∨ 2 * (edgeAt i h).2.2 ≤ h + 1 := by
  unfold edgeAt; split_ifs <;> simp <;> omega

/-! ### The cycle of a room -/

section Room

variable {R : Finset Tile} {n : ℕ} {v : Fin (n + 3) → Pt} (hc : IsBdryCycle R v)
include hc

omit hc in
theorem seqOf_mod (m : ℕ) : seqOf v m = seqOf v (m % (n + 3)) := by
  simp [seqOf, fm]

theorem exists_vertex_of_key (m : ℕ) {i h : ℤ}
    (hk : stepKey (seqOf v m) (seqOf v (m + 1)) = some (i, h)) (P : Pt → Prop)
    (hP : P (edgeAt i h).1 ∨ P (edgeAt i h).2) : ∃ m', P (seqOf v m') := by
  rcases eq_edgeAt_of_key (seqOf_isStep hc m) hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hP with hP | hP
  · exact ⟨m, by rw [h1]; exact hP⟩
  · exact ⟨m + 1, by rw [h2]; exact hP⟩
  · exact ⟨m + 1, by rw [h2]; exact hP⟩
  · exact ⟨m, by rw [h1]; exact hP⟩

/-- What a source tells about the cycle: all its tiles have odd column count, and the cycle has
a vertex in its column at or above it, and a vertex at or below it. -/
theorem source_facts {s : Pt} (hs : IsSource R s) :
    (∀ t ∈ cand s, cntN (seqOf v) (n + 3) t.i (height t) % 2 = 1) ∧
    (∃ m, (seqOf v m).1 = s.1 ∧ s.2 ≤ (seqOf v m).2) ∧ (∃ m, (seqOf v m).2 ≤ s.2) := by
  have hsum : (s.1 + s.2) % 2 = 0 := by
    obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ := hs.1; omega
  have hodd : ∀ t ∈ cand s, cntN (seqOf v) (n + 3) t.i (height t) % 2 = 1 :=
    fun t ht => (mem_iff_odd hc t).1 (hs.2 t (mem_verts_of_cand hsum ht))
  have ht1 : (⟨s.1, s.2, false⟩ : Tile) ∈ cand s := by simp [cand]
  have h1 := hodd _ ht1
  simp only [height, Bool.false_eq_true, if_false, add_zero] at h1
  refine ⟨hodd, ?_, ?_⟩
  · -- a step in column `s.1` above `s`
    have hpos : 0 < cntN (seqOf v) (n + 3) s.1 (2 * s.2) := by omega
    obtain ⟨m, hm⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hm
    rcases hk : stepKey (seqOf v m) (seqOf v (m + 1)) with _ | ⟨⟨a, h⟩⟩
    · rw [hk, keyGEB_none] at hm; exact absurd hm.2 (by simp)
    · rw [hk, keyGEB_some] at hm
      obtain ⟨rfl, hh⟩ := hm.2
      obtain ⟨m', hm'⟩ := exists_vertex_of_key hc m hk (fun q => q.1 = s.1 ∧ h ≤ 2 * q.2)
        (edgeAt_high s.1 h)
      exact ⟨m', hm'.1, by omega⟩
  · -- a vertex at or below `s`: otherwise the column count would be odd far below the room
    by_contra H
    simp only [not_exists, not_le] at H
    obtain ⟨M, hM⟩ := (R.image (fun t => -height t)).exists_le
    set Lh := min (2 * s.2) (-M - 1) with hLh
    have hnot : tileAt s.1 Lh ∉ R := by
      intro hmem
      have := hM _ (Finset.mem_image_of_mem _ hmem)
      rw [height_tileAt] at this
      omega
    have heq : cntN (seqOf v) (n + 3) s.1 Lh = cntN (seqOf v) (n + 3) s.1 (2 * s.2) := by
      unfold cntN
      congr 1
      apply Finset.filter_congr
      intro m _
      rcases hk : stepKey (seqOf v m) (seqOf v (m + 1)) with _ | ⟨⟨a, h⟩⟩
      · simp [keyGEB_none]
      · rw [keyGEB_some, keyGEB_some]
        constructor
        · rintro ⟨rfl, hh⟩
          refine ⟨rfl, ?_⟩
          obtain ⟨m', hm'⟩ := exists_vertex_of_key hc m hk (fun q => 2 * q.2 ≤ h + 1)
            (edgeAt_low s.1 h)
          have := H m'
          omega
        · rintro ⟨rfl, hh⟩; exact ⟨rfl, by omega⟩
    have := (mem_iff_odd hc (tileAt s.1 Lh)).not.1 hnot
    rw [height_tileAt] at this
    simp only [tileAt] at this
    omega

omit hc in
/-- The number of turns of the cycle, as a sum along the periodic walk. -/
theorem card_turns_eq :
    (Finset.univ.filter fun k : Fin (n + 3) => v (k + 1) - v k ≠ v k - v (k - 1)).card =
      tsum (seqOf v) 1 (n + 3) := by
  set f : ℕ → ℕ := fun j => if seqOf v (j + 1) - seqOf v j ≠ seqOf v j - seqOf v (j + (n + 3) - 1)
    then 1 else 0 with hf
  have e : ∀ k : Fin (n + 3),
      (if v (k + 1) - v k ≠ v k - v (k - 1) then 1 else 0) = f k.val := by
    intro k
    have e1 : seqOf v (k.val + 1) = v (k + 1) := by rw [seqOf_succ, fm_val]
    have e2 : seqOf v (k.val + (n + 3) - 1) = v (k - 1) := by
      unfold seqOf; rw [fm_pred _ _ (by omega), fm_per, fm_val]
    simp only [hf, e1, e2, seqOf_val]
  rw [Finset.card_filter, Finset.sum_congr rfl (fun k _ => e k), Fin.sum_univ_eq_sum_range f]
  have hper : ∀ k, f (k + (n + 3)) = f k := by
    intro k
    simp only [hf, show k + (n + 3) + 1 = (k + 1) + (n + 3) by ring,
      show k + (n + 3) + (n + 3) - 1 = (k + (n + 3) - 1) + (n + 3) by omega, seqOf_per]
  rw [← sum_range_shift f (n + 3) hper 1]
  unfold tsum
  apply Finset.sum_congr rfl
  intro j _
  have hT : TurnAt (seqOf v) (1 + j) ↔ seqOf v (j + 1 + 1) - seqOf v (j + 1) ≠
      seqOf v (j + 1) - seqOf v (j + 1 + (n + 3) - 1) := by
    unfold TurnAt
    rw [show j + 1 + (n + 3) - 1 = j + (n + 3) by omega, seqOf_per, show 1 + j = j + 1 by ring,
      show j + 1 - 1 = j by omega]
  simp only [hf, hT]

omit hc in
theorem vertex_mem {m0 : ℕ} (hm0 : m0 < n + 3) (c : Pt) (m : ℕ) :
    seqOf v m - c ∈ (List.range (n + 3)).map (fun k => seqOf v (k + m0) - c) := by
  refine List.mem_map.2 ⟨(m % (n + 3) + (n + 3) - m0) % (n + 3),
    List.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
  have e : ((m % (n + 3) + (n + 3) - m0) % (n + 3) + m0) % (n + 3) = m % (n + 3) := by
    rw [Nat.mod_add_mod, show m % (n + 3) + (n + 3) - m0 + m0 = m % (n + 3) + (n + 3) by omega,
      Nat.add_mod_right, Nat.mod_mod]
  rw [seqOf_mod ((m % (n + 3) + (n + 3) - m0) % (n + 3) + m0), seqOf_mod m, e]

/-- Rotating the boundary cycle to its least vertex and translating by an even vector gives a
`Good` walk, provided the room has at most nine sides. -/
theorem exists_good {P : Finset Pt} (hP : IsPostSet R P) (h9 : tsum (seqOf v) 1 (n + 3) ≤ 9) :
    ∃ m0 < n + 3, ∃ a d : ℤ, Good (fun k => seqOf v (k + m0) - (2 * a, 2 * d)) (n + 3) := by
  obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image (Finset.range (n + 3))
    (fun k => toLex (seqOf v k)) ⟨0, by simp⟩
  have hm0' := Finset.mem_range.1 hm0
  refine ⟨m0, hm0', (seqOf v m0).1 / 2, (seqOf v m0).2 / 2, ?_⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [show k + (n + 3) + m0 = (k + m0) + (n + 3) by ring, seqOf_per]
  · intro i j hi hj h
    simp only [sub_left_inj] at h
    rw [seqOf_mod (i + m0), seqOf_mod (j + m0)] at h
    have h' := seqOf_inj hc (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    have := Nat.ModEq.add_right_cancel' m0 h'
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · simp only [zero_add, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro k hk
    have := hmin ((k + m0) % (n + 3)) (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
    rw [← seqOf_mod, Prod.Lex.toLex_le_toLex] at this
    simp only [zero_add, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro k
    rw [show k + 1 + m0 = k + m0 + 1 by ring]
    exact isStep_sub _ _ (seqOf_isStep hc _)
  · intro k hk hA
    simp only [isAPoint_sub] at hA
    have ht := hc.turn_of_posts hP (fm n (k + m0)) hA
    unfold TurnAt
    simp only [sub_sub_sub_cancel_right]
    rw [show k + 1 + m0 = k + m0 + 1 by ring, show k - 1 + m0 = k + m0 - 1 by omega]
    have e : seqOf v (k + m0 - 1) = v (fm n (k + m0) - 1) := by
      unfold seqOf; rw [fm_pred _ _ (by omega)]
    rw [seqOf_succ, e]
    exact ht
  · rw [tsum_shift _ _ _ _ (fun k => seqOf_per k)]
    exact h9

end Room

end UnilluminableRooms
