import LatinImbalance.LatinImbalanceFullStatement

/-! # Repairing rankings by eliminating legally swappable inversions -/

namespace LatinImbalanceFull
open LatinImbalance Finset

variable {k n : ℕ}

private def Free (L : LatinRect k n) (i : Fin k) (x y : Fin n) : Prop :=
  ∀ j, j ≠ i → L.col i y ≠ L.col j x ∧ L.col i x ≠ L.col j y

private def exchange (L : LatinRect k n) (i : Fin k) (x y : Fin n) (h : Free L i x y) :
    LatinRect k n where
  col j := if j = i then (Equiv.swap x y).trans (L.col i) else L.col j
  col_inj z := by
    have avoid (j : Fin k) (hj : j ≠ i) : L.col i (Equiv.swap x y z) ≠ L.col j z := by
      by_cases hx : z = x
      · subst z; simpa using (h j hj).1
      by_cases hy : z = y
      · subst z; simpa using (h j hj).2
      rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      exact (L.col_inj z).ne hj.symm
    intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      exact False.elim (avoid b hb (by simpa [hb] using hab))
    by_cases hb : b = i
    · subst b
      exact False.elim (avoid a ha (by simpa [ha] using hab.symm))
    exact L.col_inj z (by simpa [ha, hb] using hab)

private lemma improve {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → ℕ) (x : α) (hx : f x < g x) (h : ∀ y, y ≠ x → f y = g y) :
    ∑ y, f y < ∑ y, g y := by
  exact sum_lt_sum (fun y _ => by
    by_cases he : y = x
    · subst y; exact hx.le
    exact (h y he).le) ⟨x, mem_univ _, hx⟩

private lemma improvePair {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → ℕ) (x y : α) (hne : x ≠ y) (hxy : f x + f y < g x + g y)
    (h : ∀ z, z ≠ x → z ≠ y → f z = g z) :
    ∑ z, f z < ∑ z, g z := by
  have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have he : ∑ z ∈ (univ.erase x).erase y, f z = ∑ z ∈ (univ.erase x).erase y, g z :=
    sum_congr rfl fun z hz => h z (mem_erase.mp (mem_erase.mp hz).2).1 (mem_erase.mp hz).1
  rw [← sum_erase_add _ f (mem_univ x), ← sum_erase_add _ g (mem_univ x),
    ← sum_erase_add _ f hy, ← sum_erase_add _ g hy, he]
  omega

private def weight (p : Fin k → Equiv.Perm (Fin n)) (L : LatinRect k n) (i : Fin k)
    (x : Fin n) : ℕ := (p i x).val * (L.col i x).val

private lemma ordered (hkn : k ≤ n) (p : Fin k → Equiv.Perm (Fin n)) :
    ∃ L : LatinRect k n, ∀ i x y, Free L i x y → L.col i y < L.col i x → p i y < p i x := by
  classical
  let := Fintype.ofFinite (LatinRect k n)
  let := nonempty_latinRect hkn
  obtain ⟨L, _, hL⟩ := univ.exists_max_image
    (fun L : LatinRect k n => ∑ i, ∑ x, weight p L i x) univ_nonempty
  refine ⟨L, fun i x y hfree hlt => ?_⟩
  have hne : x ≠ y := fun h => hlt.ne (by rw [h])
  by_contra! h
  have hp : (p i x).val < (p i y).val := Fin.lt_def.mp (lt_of_le_of_ne h ((p i).injective.ne hne))
  have hl : (L.col i y).val < (L.col i x).val := hlt
  let R := exchange L i x y hfree
  apply (hL R (mem_univ _)).not_gt
  refine improve _ _ i ?_ ?_
  · refine improvePair _ _ x y hne ?_ ?_
    · simp only [weight, R, exchange, ite_true, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt hp) (Nat.sub_pos_of_lt hl)]
    · intro z hx hy
      simp [weight, R, exchange, Equiv.swap_apply_of_ne_of_ne hx hy]
  · intro j hj
    simp [weight, R, exchange, hj]

private lemma prefixCard (p : Equiv.Perm (Fin n)) (x : Fin n) :
    #{y | p y < p x} = (p x).val := by
  rw [← Fin.card_Iio, ← card_image_of_injective _ p.injective]
  congr 1
  ext y
  simp [← Equiv.eq_symm_apply]

/-- Each other row can veto at most two partners for a given symbol. -/
theorem repair : RepairStatement := by
  classical
  intro k n hkn p
  obtain ⟨L, hL⟩ := ordered hkn p
  refine ⟨L, fun i x => ?_⟩
  let J := univ.erase i
  let bad := J.image (fun j => (L.col i).symm (L.col j x)) ∪
             J.image (fun j => (L.col j).symm (L.col i x))
  have veto (y : Fin n) (hy : y ∉ bad) : Free L i x y := by
    intro j hj
    have hj' : j ∈ J := mem_erase.mpr ⟨hj, mem_univ _⟩
    constructor
    · intro e
      apply hy
      exact mem_union_left _ (mem_image.mpr ⟨j, hj', by simp [← e]⟩)
    · intro e
      apply hy
      exact mem_union_right _ (mem_image.mpr ⟨j, hj', by simp [e]⟩)
  have hb : #bad ≤ (k - 1) + (k - 1) := by
    have he : #J = k - 1 := by simp [J]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans he.le)
      (card_image_le.trans he.le))
  let A := univ.filter fun y => L.col i y < L.col i x
  let C := univ.filter fun y => p i y < p i x
  have hA : #A = (L.col i x).val := prefixCard _ _
  have hC : #C = (p i x).val := prefixCard _ _
  have ac : A ⊆ C ∪ bad := by
    intro y hy
    by_cases e : y ∈ bad
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hL i x y (veto y e) (mem_filter.mp hy).2⟩)
  have ca : C ⊆ A ∪ bad := by
    intro y hy
    by_cases e : y ∈ bad
    · exact mem_union_right _ e
    have hp := (mem_filter.mp hy).2
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rcases lt_trichotomy (L.col i y) (L.col i x) with l|l|l
    · exact l
    · exact False.elim (hp.ne (congrArg (p i) ((L.col i).injective l)))
    · exact False.elim (hp.not_gt (hL i y x (fun j hj => (veto y e j hj).symm) l))
  have a := (card_le_card ac).trans (card_union_le _ _)
  have b := (card_le_card ca).trans (card_union_le _ _)
  have hk := i.isLt
  have h₁ : (L.col i x).val + 2 ≤ (p i x).val + 2 * k := by omega
  have h₂ : (p i x).val + 2 ≤ (L.col i x).val + 2 * k := by omega
  have h₃ : ((L.col i x).val : ℝ) + 2 ≤ (p i x).val + 2 * (k : ℝ) := by exact_mod_cast h₁
  have h₄ : ((p i x).val : ℝ) + 2 ≤ (L.col i x).val + 2 * (k : ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

end LatinImbalanceFull
