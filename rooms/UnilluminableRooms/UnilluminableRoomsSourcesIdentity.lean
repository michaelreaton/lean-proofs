import UnilluminableRooms.UnilluminableRoomsSourcesCount

/-!
# Rooms with `n` sources: the identity `N - 12 n = ∑ credit`

Throughout, `R` is a room with boundary cycle `v` and no posts.
-/

namespace UnilluminableRooms
namespace Sources

open Finset

theorem fin_succ_ne_pred {L : ℕ} (j : Fin (L + 3)) : j + 1 ≠ j - 1 := by
  intro h
  have h1 : j + 1 + 1 = j + 0 := by rw [h, sub_add_cancel, add_zero]
  rw [add_assoc] at h1
  have h2 := add_left_cancel h1
  have := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

section Room

variable {R : Finset Tile} {L : ℕ} {v : Fin (L + 3) → Pt}

theorem corner_of_room (hP : IsPostSet R ∅) {p : Pt} (hA : ¬ IsAPoint p) (hin : InRoom R p) :
    IsCorner R p :=
  hP.2 p hA hin (by simp)

theorem on_cycle_of_bdry (hc : IsBdryCycle R v) {p q : Pt} (h : IsBdryEdge R p q) :
    ∃ j, v j = p := by
  obtain ⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (hc.bd p q).1 h
  · exact ⟨i, h1⟩
  · exact ⟨i + 1, h2⟩

theorem trans_iff {a : Pt} (ha : IsAPoint a) (k : Fin 8) :
    trans (fb R a) k = true ↔ IsBdryEdge R a (a + dir k) := by
  rw [bdry_radial R ha k]
  unfold trans fb
  by_cases h1 : tileA a (k - 1) ∈ R <;> by_cases h2 : tileA a k ∈ R <;> simp [h1, h2]

theorem on_cycle_of_A (hc : IsBdryCycle R v) {a : Pt} (ha : IsAPoint a) (hin : a ∈ pts R)
    (hnot : ¬ ∀ k, tileA a k ∈ R) : ∃ j, v j = a := by
  obtain ⟨t, ht, hat⟩ := mem_pts.1 hin
  obtain ⟨k1, rfl⟩ := (mem_verts_A ha t).1 hat
  push Not at hnot
  obtain ⟨k2, hk2⟩ := hnot
  obtain ⟨k, hk⟩ := fan_trans (fb R a) ⟨k1, by simp [fb, ht]⟩ ⟨k2, by simp [fb, hk2]⟩
  exact on_cycle_of_bdry hc ((trans_iff ha k).1 hk)

theorem on_cycle_of_corner (hc : IsBdryCycle R v) {p : Pt} (h : IsCorner R p) : ∃ j, v j = p := by
  obtain ⟨⟨q, hq⟩, _⟩ := h
  exact on_cycle_of_bdry hc hq

theorem pred_step (hc : IsBdryCycle R v) (j : Fin (L + 3)) : IsStep (v j) (v (j - 1)) := by
  have := hc.isStep (j - 1)
  rw [sub_add_cancel] at this
  exact isStep_symm this

theorem bdry_pred (hc : IsBdryCycle R v) (j : Fin (L + 3)) : IsBdryEdge R (v j) (v (j - 1)) := by
  have := hc.bdry_succ (j - 1)
  rw [sub_add_cancel] at this
  exact this.symm

/-- At a boundary A-point the fan has exactly two boundary edges. -/
theorem tcnt_two (hc : IsBdryCycle R v) {j : Fin (L + 3)} (ha : IsAPoint (v j)) :
    tcnt (fb R (v j)) = 2 := by
  obtain ⟨k1, hk1⟩ := step_A ha (hc.isStep j)
  obtain ⟨k2, hk2⟩ := step_A ha (pred_step hc j)
  have hne : k1 ≠ k2 := by
    intro e; subst e
    exact fin_succ_ne_pred j (hc.inj (hk1.trans hk2.symm))
  have : univ.filter (fun k => trans (fb R (v j)) k = true) = {k1, k2} := by
    ext k
    rw [mem_filter, trans_iff ha, hc.nbrs, hk1, hk2]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, add_right_inj]
    constructor
    · rintro (h | h) <;> [exact Or.inl (dir_inj h); exact Or.inr (dir_inj h)]
    · rintro (rfl | rfl) <;> simp
  unfold tcnt
  rw [this, card_pair hne]

/-- A boundary A-point is a corner iff its fan is not flat. -/
theorem corner_iff_flat (hc : IsBdryCycle R v) {j : Fin (L + 3)} (ha : IsAPoint (v j)) :
    IsCorner R (v j) ↔ flatB (fb R (v j)) = false := by
  have key : (∃ w, IsBdryEdge R (v j) (v j + w) ∧ IsBdryEdge R (v j) (v j - w)) ↔
      flatB (fb R (v j)) = true := by
    rw [flatB_iff]
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨hne, t, ⟨_, hp, hq⟩, _⟩ := id h1
      obtain ⟨k, hk⟩ := step_A ha (isStep_of_mem hp hq hne)
      have hw : w = dir k := by
        have := hk; rw [add_right_inj] at this; exact this
      refine ⟨k, (trans_iff ha k).2 (hw ▸ h1), (trans_iff ha (k + 4)).2 ?_⟩
      rw [dir_add_four, ← sub_eq_add_neg, ← hw]; exact h2
    · rintro ⟨k, h1, h2⟩
      refine ⟨dir k, (trans_iff ha k).1 h1, ?_⟩
      have := (trans_iff ha (k + 4)).1 h2
      rwa [dir_add_four, ← sub_eq_add_neg] at this
  unfold IsCorner
  rw [key]
  constructor
  · rintro ⟨_, h⟩; simpa using h
  · intro h
    exact ⟨⟨_, hc.bdry_succ j⟩, by simp [h]⟩

/-- Along the cycle, a C-point lies between an A-point and a B-point. -/
theorem C_flank (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) {j : Fin (L + 3)}
    (hj : IsCPoint (v j)) :
    (IsAPoint (v (j - 1)) ∧ IsBPoint (v (j + 1))) ∨ (IsBPoint (v (j - 1)) ∧ IsAPoint (v (j + 1))) := by
  have s1 := hc.isStep j
  have s2 := pred_step hc j
  have n1 : ¬ IsCPoint (v (j + 1)) := fun h => (step_kinds s1).2.2 ⟨hj, h⟩
  have n2 : ¬ IsCPoint (v (j - 1)) := fun h => (step_kinds s2).2.2 ⟨hj, h⟩
  have hne : v (j + 1) ≠ v (j - 1) := fun e => fin_succ_ne_pred j (hc.inj e)
  by_contra hcon
  have hsame : (IsAPoint (v (j + 1)) ∧ IsAPoint (v (j - 1))) ∨
      (IsBPoint (v (j + 1)) ∧ IsBPoint (v (j - 1))) := by
    rcases kind_cases (v (j + 1)) with h1 | h1 | h1 <;>
      rcases kind_cases (v (j - 1)) with h2 | h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (Or.inr ⟨h2, h1⟩) hcon
    · exact absurd h2 n2
    · exact absurd (Or.inl ⟨h2, h1⟩) hcon
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h2 n2
    all_goals exact absurd h1 n1
  have hopp := C_opposite hj s1 s2 hne hsame
  have hcor := corner_of_room hP (C_not_A hj) (hc.inRoom j)
  apply hcor.2
  refine ⟨v (j + 1) - v j, ?_, ?_⟩
  · rw [add_sub_cancel]; exact hc.bdry_succ j
  · rw [hopp]; exact bdry_pred hc j

/-! ### Index sets on the cycle -/

def IA (v : Fin (L + 3) → Pt) : Finset (Fin (L + 3)) := univ.filter fun j => IsAPoint (v j)

def IB (v : Fin (L + 3) → Pt) : Finset (Fin (L + 3)) := univ.filter fun j => IsBPoint (v j)

def IC (v : Fin (L + 3) → Pt) : Finset (Fin (L + 3)) := univ.filter fun j => IsCPoint (v j)

/-- The A-points and B-points on the cycle alternate once the C-points are skipped. -/
theorem card_IA_eq_card_IB (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) :
    (IA v).card = (IB v).card := by
  refine card_bij (fun j _ => if IsBPoint (v (j + 1)) then j + 1 else j + 1 + 1) ?_ ?_ ?_
  · intro j hj
    simp only [IA, mem_filter, mem_univ, true_and] at hj
    simp only [IB, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h
    · have hC : IsCPoint (v (j + 1)) := by
        rcases kind_cases (v (j + 1)) with h1 | h1 | h1
        · exact absurd ⟨hj, h1⟩ (step_kinds (hc.isStep j)).1
        · exact absurd h1 h
        · exact h1
      rcases C_flank hc hP hC with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · rw [add_sub_cancel_right] at h1; exact absurd hj (B_not_A h1)
  · intro j₁ h₁ j₂ h₂ e
    simp only [IA, mem_filter, mem_univ, true_and] at h₁ h₂
    have notA : ∀ j, IsAPoint (v j) → ¬ IsAPoint (v (j + 1)) :=
      fun j hj h => (step_kinds (hc.isStep j)).1 ⟨hj, h⟩
    split_ifs at e with c1 c2 c2
    · exact add_right_cancel e
    · -- j₁ + 1 = j₂ + 1 + 1, so v (j₂ + 1) = v j₁ is an A-point
      have : j₁ = j₂ + 1 := add_right_cancel e
      exact absurd (this ▸ h₁) (notA j₂ h₂)
    · have : j₁ + 1 = j₂ := add_right_cancel e
      exact absurd (this ▸ h₂) (notA j₁ h₁)
    · exact add_right_cancel (add_right_cancel e)
  · intro b hb
    simp only [IB, mem_filter, mem_univ, true_and] at hb
    have s := pred_step hc b
    rcases kind_cases (v (b - 1)) with h1 | h1 | h1
    · refine ⟨b - 1, by simp [IA, h1], ?_⟩
      simp only [sub_add_cancel, hb, if_true]
    · exact absurd ⟨hb, h1⟩ (step_kinds s).2.1
    · rcases C_flank hc hP h1 with ⟨h2, _⟩ | ⟨_, h3⟩
      · refine ⟨b - 1 - 1, by simp [IA, h2], ?_⟩
        simp only [sub_add_cancel, C_not_B h1, if_false]
      · rw [sub_add_cancel] at h3; exact absurd h3 (B_not_A hb)

/-! ### From indices to points -/

theorem Bset_eq (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) : Bset R = (IB v).image v := by
  ext p
  simp only [Bset, IB, mem_filter, mem_image, mem_univ, true_and, mem_pts]
  constructor
  · rintro ⟨hin, hB⟩
    obtain ⟨j, hj⟩ := on_cycle_of_corner hc (corner_of_room hP (B_not_A hB) hin)
    exact ⟨j, hj ▸ hB, hj⟩
  · rintro ⟨j, hB, rfl⟩
    exact ⟨hc.inRoom j, hB⟩

theorem Cset_eq (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) : Cset R = (IC v).image v := by
  ext p
  simp only [Cset, IC, mem_filter, mem_image, mem_univ, true_and, mem_pts]
  constructor
  · rintro ⟨hin, hC⟩
    obtain ⟨j, hj⟩ := on_cycle_of_corner hc (corner_of_room hP (C_not_A hC) hin)
    exact ⟨j, hj ▸ hC, hj⟩
  · rintro ⟨j, hC, rfl⟩
    exact ⟨hc.inRoom j, hC⟩

theorem KA_eq (hc : IsBdryCycle R v) : KA R = (IA v).image v := by
  ext p
  simp only [KA, Aset, IA, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hin, hA⟩, hnot⟩
    obtain ⟨j, hj⟩ := on_cycle_of_A hc hA hin hnot
    exact ⟨j, hj ▸ hA, hj⟩
  · rintro ⟨j, hA, rfl⟩
    refine ⟨⟨mem_pts.2 (hc.inRoom j), hA⟩, fun h => hc.not_interior j ((interior_iff hA).2 h)⟩

theorem KA_flat_eq (hc : IsBdryCycle R v) :
    (KA R).filter (fun a => flatB (fb R a) = false) =
      ((IA v).filter fun j => v (j + 1) - v j ≠ v j - v (j - 1)).image v := by
  rw [KA_eq hc, filter_image]
  congr 1
  ext j
  simp only [IA, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hA, hf⟩
    refine ⟨hA, ?_⟩
    obtain ⟨k, hk, hturn⟩ := (hc.corner_iff (v j)).1 ((corner_iff_flat hc hA).2 hf)
    rw [hc.inj hk]; exact hturn
  · rintro ⟨hA, hturn⟩
    exact ⟨hA, (corner_iff_flat hc hA).1 ((hc.corner_iff (v j)).2 ⟨j, rfl, hturn⟩)⟩

/-- The number of sides: B-points, C-points and non-flat boundary A-points. -/
theorem card_turns (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) :
    (univ.filter fun j : Fin (L + 3) => v (j + 1) - v j ≠ v j - v (j - 1)).card =
      (Bset R).card + (Cset R).card +
        ((KA R).filter (fun a => flatB (fb R a) = false)).card := by
  set T := univ.filter fun j : Fin (L + 3) => v (j + 1) - v j ≠ v j - v (j - 1) with hT
  have turnBC : ∀ j, ¬ IsAPoint (v j) → j ∈ T := by
    intro j hA
    simp only [hT, mem_filter, mem_univ, true_and]
    exact hc.turn_of_posts hP j hA
  rw [Bset_eq hc hP, Cset_eq hc hP, KA_flat_eq hc, card_image_of_injective _ hc.inj,
    card_image_of_injective _ hc.inj, card_image_of_injective _ hc.inj]
  rw [← card_filter_add_card_filter_not (s := T) (fun j => IsAPoint (v j))]
  have h1 : T.filter (fun j => IsAPoint (v j)) =
      (IA v).filter fun j => v (j + 1) - v j ≠ v j - v (j - 1) := by
    ext j; simp [hT, IA, and_comm]
  have h2 : T.filter (fun j => ¬ IsAPoint (v j)) = IB v ∪ IC v := by
    ext j
    simp only [mem_filter, mem_union, IB, IC, mem_univ, true_and]
    constructor
    · rintro ⟨_, hA⟩
      rcases kind_cases (v j) with h | h | h
      · exact absurd h hA
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨turnBC j (B_not_A h), B_not_A h⟩
      · exact ⟨turnBC j (C_not_A h), C_not_A h⟩
  have hdisj : Disjoint (IB v) (IC v) := by
    unfold IB IC
    rw [disjoint_filter]; intro j _ hB hC; exact C_not_B hC hB
  rw [h1, h2, card_union_of_disjoint hdisj]
  ring

/-! ### C-points and spokes -/

theorem Cset_tcount (hP : IsPostSet R ∅) {c : Pt} (hcs : c ∈ Cset R) :
    tcount R c = 1 ∨ tcount R c = 3 := by
  simp only [Cset, mem_filter, mem_pts] at hcs
  exact tcount_C_corner hcs.2 hcs.1 (corner_of_room hP (C_not_A hcs.2) hcs.1)

/-- Sums over spokes are cardinalities of sets of spokes. -/
theorem sum_flags (s : Finset Pt) (Q : Pt → Fin 8 → Prop) [∀ a, DecidablePred (Q a)] :
    ∑ a ∈ s, (univ.filter (Q a)).card = ((s ×ˢ (univ : Finset (Fin 8))).filter
      (fun x => Q x.1 x.2)).card := by
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun a _ => ?_)
  rw [card_filter]

theorem flags_image (s : Finset Pt) (Q : Pt → Fin 8 → Prop) [∀ a, DecidablePred (Q a)]
    (hinj : ∀ a ∈ s, ∀ a' ∈ s, ∀ k k', Q a k → Q a' k' → a + dir k = a' + dir k' →
      a = a' ∧ k = k') :
    ∑ a ∈ s, (univ.filter (Q a)).card = (((s ×ˢ (univ : Finset (Fin 8))).filter
      (fun x => Q x.1 x.2)).image (fun x => x.1 + dir x.2)).card := by
  rw [sum_flags, card_image_of_injOn]
  rintro ⟨a, k⟩ hx ⟨a', k'⟩ hx' e
  simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hx hx'
  obtain ⟨h1, h2⟩ := hinj a hx.1 a' hx'.1 k k' hx.2 hx'.2 e
  rw [h1, h2]

theorem near_pos_of {R : Finset Tile} {a : Pt} {k : Fin 8} {m : ℕ} (h : nearK (fb R a) k = m)
    (hm : 1 ≤ m) : 1 ≤ nearK (fb R a) k := h ▸ hm

theorem even_add_four {k : Fin 8} (hk : k.val % 2 = 0) : (k + 4).val % 2 = 0 := by
  revert k; decide

/-- Full spokes are the C-points in three tiles. -/
theorem sum_rS (hP : IsPostSet R ∅) : ∑ a ∈ Aset R, rS (fb R a) = (C3 R).card := by
  unfold rS
  rw [flags_image]
  · congr 1
    ext c
    rw [mem_image]
    constructor
    · rintro ⟨⟨a, k⟩, hx, rfl⟩
      simp only [mem_filter, mem_product, mem_univ, and_true] at hx
      obtain ⟨haS, hk, hn⟩ := hx
      have ha : IsAPoint a := (mem_filter.1 haS).2
      have hcs := mem_Cset_of_near ha hk (near_pos_of hn (by norm_num))
      refine mem_filter.2 ⟨hcs, ?_⟩
      have := tcount_C R ha hk
      rcases Cset_tcount hP hcs with h | h <;> omega
    · intro hc3
      obtain ⟨hcs, h3⟩ := mem_filter.1 hc3
      have hC : IsCPoint c := (mem_filter.1 hcs).2
      obtain ⟨a, k, ha, hk, rfl⟩ := exists_side hC
      have ht := tcount_C R ha hk
      have l1 := nearK_le (fb R a) k
      have l2 := nearK_le (fb R (a + dir k + dir k)) (k + 4)
      by_cases hn : nearK (fb R a) k = 2
      · have h1 : 1 ≤ nearK (fb R a) k := by omega
        exact ⟨(a, k), mem_filter.2 ⟨mem_product.2 ⟨mem_Aset_of_near ha h1, mem_univ _⟩, hk, hn⟩, rfl⟩
      · have h2 : nearK (fb R (a + dir k + dir k)) (k + 4) = 2 := by omega
        have h1 : 1 ≤ nearK (fb R (a + dir k + dir k)) (k + 4) := by omega
        exact ⟨(a + dir k + dir k, k + 4), mem_filter.2 ⟨mem_product.2
          ⟨mem_Aset_of_near (isA_add_dir_dir ha k) h1, mem_univ _⟩, even_add_four hk, h2⟩, far_back a k⟩
  · intro a haS a' haS' k k' ⟨hk, hn⟩ ⟨hk', hn'⟩ e
    have ha : IsAPoint a := (mem_filter.1 haS).2
    have ha' : IsAPoint a' := (mem_filter.1 haS').2
    rcases two_sides ha ha' hk hk' e with h | ⟨rfl, rfl⟩
    · exact h
    · have hcs := mem_Cset_of_near ha hk (near_pos_of hn (by norm_num))
      have := tcount_C R ha hk
      rcases Cset_tcount hP hcs with h | h <;> omega

/-- Partial spokes at C-points in three tiles are the C-points in three tiles. -/
theorem sum_dS (hP : IsPostSet R ∅) : ∑ a ∈ Aset R, dS R a = (C3 R).card := by
  unfold dS
  rw [flags_image]
  · congr 1
    ext c
    rw [mem_image]
    constructor
    · rintro ⟨⟨a, k⟩, hx, rfl⟩
      simp only [mem_filter, mem_product, mem_univ, and_true] at hx
      obtain ⟨haS, hk, hn, h3⟩ := hx
      have ha : IsAPoint a := (mem_filter.1 haS).2
      exact mem_filter.2 ⟨mem_Cset_of_near ha hk (near_pos_of hn le_rfl), h3⟩
    · intro hc3
      obtain ⟨hcs, h3⟩ := mem_filter.1 hc3
      have hC : IsCPoint c := (mem_filter.1 hcs).2
      obtain ⟨a, k, ha, hk, rfl⟩ := exists_side hC
      have ht := tcount_C R ha hk
      have l1 := nearK_le (fb R a) k
      have l2 := nearK_le (fb R (a + dir k + dir k)) (k + 4)
      by_cases hn : nearK (fb R a) k = 1
      · have h1 : 1 ≤ nearK (fb R a) k := by omega
        exact ⟨(a, k), mem_filter.2 ⟨mem_product.2 ⟨mem_Aset_of_near ha h1, mem_univ _⟩, hk, hn, h3⟩, rfl⟩
      · have h2 : nearK (fb R (a + dir k + dir k)) (k + 4) = 1 := by omega
        have h1 : 1 ≤ nearK (fb R (a + dir k + dir k)) (k + 4) := by omega
        have h3' : tcount R (a + dir k + dir k + dir (k + 4)) = 3 := by rw [far_back]; exact h3
        exact ⟨(a + dir k + dir k, k + 4), mem_filter.2 ⟨mem_product.2
          ⟨mem_Aset_of_near (isA_add_dir_dir ha k) h1, mem_univ _⟩, even_add_four hk, h2, h3'⟩,
          far_back a k⟩
  · intro a haS a' haS' k k' ⟨hk, hn, h3⟩ ⟨hk', hn', _⟩ e
    have ha : IsAPoint a := (mem_filter.1 haS).2
    have ha' : IsAPoint a' := (mem_filter.1 haS').2
    rcases two_sides ha ha' hk hk' e with h | ⟨rfl, rfl⟩
    · exact h
    · have := tcount_C R ha hk
      omega

/-- Partial spokes are the C-points of the room. -/
theorem sum_lS (hP : IsPostSet R ∅) : ∑ a ∈ Aset R, lS (fb R a) = (Cset R).card := by
  unfold lS
  rw [flags_image]
  · congr 1
    ext c
    rw [mem_image]
    constructor
    · rintro ⟨⟨a, k⟩, hx, rfl⟩
      simp only [mem_filter, mem_product, mem_univ, and_true] at hx
      obtain ⟨haS, hk, hn⟩ := hx
      have ha : IsAPoint a := (mem_filter.1 haS).2
      exact mem_Cset_of_near ha hk (near_pos_of hn le_rfl)
    · intro hcs
      have hC : IsCPoint c := (mem_filter.1 hcs).2
      have h13 := Cset_tcount hP hcs
      obtain ⟨a, k, ha, hk, rfl⟩ := exists_side hC
      have ht := tcount_C R ha hk
      have l1 := nearK_le (fb R a) k
      have l2 := nearK_le (fb R (a + dir k + dir k)) (k + 4)
      by_cases hn : nearK (fb R a) k = 1
      · have h1 : 1 ≤ nearK (fb R a) k := by omega
        exact ⟨(a, k), mem_filter.2 ⟨mem_product.2 ⟨mem_Aset_of_near ha h1, mem_univ _⟩, hk, hn⟩, rfl⟩
      · have h2 : nearK (fb R (a + dir k + dir k)) (k + 4) = 1 := by omega
        have h1 : 1 ≤ nearK (fb R (a + dir k + dir k)) (k + 4) := by omega
        exact ⟨(a + dir k + dir k, k + 4), mem_filter.2 ⟨mem_product.2
          ⟨mem_Aset_of_near (isA_add_dir_dir ha k) h1, mem_univ _⟩, even_add_four hk, h2⟩, far_back a k⟩
  · intro a haS a' haS' k k' ⟨hk, hn⟩ ⟨hk', hn'⟩ e
    have ha : IsAPoint a := (mem_filter.1 haS).2
    have ha' : IsAPoint a' := (mem_filter.1 haS').2
    rcases two_sides ha ha' hk hk' e with h | ⟨rfl, rfl⟩
    · exact h
    · have hcs := mem_Cset_of_near ha hk (near_pos_of hn le_rfl)
      have := tcount_C R ha hk
      rcases Cset_tcount hP hcs with h | h <;> omega

theorem Cset_card (hP : IsPostSet R ∅) : (Cset R).card = (C3 R).card + (C1 R).card := by
  unfold C3 C1
  rw [← card_union_of_disjoint]
  · congr 1
    ext c
    simp only [mem_union, mem_filter]
    constructor
    · intro h; rcases Cset_tcount hP h with e | e <;> simp [h, e]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [disjoint_filter]; intro c _ h1 h3; omega

/-- **The counting identity.** -/
theorem sides_identity (hc : IsBdryCycle R v) (hP : IsPostSet R ∅) :
    ((univ.filter fun j : Fin (L + 3) => v (j + 1) - v j ≠ v j - v (j - 1)).card : ℤ) -
      12 * (Src R).card = ∑ a ∈ KA R, credit R a := by
  rw [card_turns hc hP]
  have hB : (Bset R).card = (KA R).card := by
    rw [Bset_eq hc hP, KA_eq hc, card_image_of_injective _ hc.inj,
      card_image_of_injective _ hc.inj, card_IA_eq_card_IB hc hP]
  have hsplit : ∀ f : Pt → ℕ, ∑ a ∈ Aset R, f a = ∑ a ∈ Src R, f a + ∑ a ∈ KA R, f a := by
    intro f
    unfold Src KA
    rw [sum_filter_add_sum_filter_not]
  have hfull : ∀ a ∈ Src R, fb R a = fun _ => true := by
    intro a ha
    funext k
    simp only [Src, mem_filter] at ha
    simp [fb, ha.2 k]
  have hr := sum_rS hP
  have hd := sum_dS hP
  have hl := sum_lS hP
  rw [hsplit] at hr hd hl
  have hrS : ∑ a ∈ Src R, rS (fb R a) = 4 * (Src R).card := by
    rw [sum_congr rfl (fun a ha => by rw [hfull a ha]), sum_const, smul_eq_mul, mul_comm]
    rfl
  have hlS : ∑ a ∈ Src R, lS (fb R a) = 0 := by
    rw [sum_congr rfl (fun a ha => by rw [hfull a ha])]
    simp only [sum_const, smul_eq_mul]
    have : lS (fun _ => true) = 0 := by decide
    rw [this, mul_zero]
  have hdS : ∑ a ∈ Src R, dS R a = 0 := by
    apply sum_eq_zero
    intro a ha
    have := dS_le R a
    rw [hfull a ha] at this
    have h0 : lS (fun _ => true) = 0 := by decide
    omega
  rw [hrS] at hr
  rw [hlS] at hl
  rw [hdS] at hd
  have hflat : ((KA R).filter (fun a => flatB (fb R a) = false)).card =
      ∑ a ∈ KA R, (1 - flatN R a) := by
    rw [card_filter]
    apply sum_congr rfl
    intro a _
    unfold flatN
    cases flatB (fb R a) <;> simp
  have hflat' : (((KA R).filter (fun a => flatB (fb R a) = false)).card : ℤ) =
      (KA R).card - ∑ a ∈ KA R, (flatN R a : ℤ) := by
    rw [hflat, Nat.cast_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold flatN
    cases flatB (fb R a) <;> simp
  have hC := Cset_card hP
  unfold credit
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const]
  push_cast
  rw [hflat']
  have e1 : (∑ a ∈ KA R, (rS (fb R a) : ℤ)) = (C3 R).card - 4 * (Src R).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hr; push_cast at this; linarith
  have e2 : (∑ a ∈ KA R, (dS R a : ℤ)) = (C3 R).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hd; push_cast at this; linarith
  have e3 : (∑ a ∈ KA R, (lS (fb R a) : ℤ)) = (Cset R).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hl; push_cast at this; linarith
  rw [e1, e2, e3, hB]
  push_cast [hC]
  ring

end Room

end Sources
end UnilluminableRooms
