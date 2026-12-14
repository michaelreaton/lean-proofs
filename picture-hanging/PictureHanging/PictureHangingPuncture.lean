import PictureHanging.PictureHangingStatement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Picture-hanging puzzles: removing a nail at fixed threshold (proofs)

Proofs of `PunctureStatement`, `Question6Statement` and `TopNoHomStatement` from
`PictureHanging/PictureHangingStatement.lean` (Verhoeff, arXiv:2605.27617v1, §8, sixth question).

The substitution: discard a nail `z`, replace each `z` by the product of `k + 1` distinct
listed nails, square the listed nails.  If at least `k` old nails are removed, the
original already died with `z` kept, and the substitution commutes with removal.  If
fewer than `k` are removed, at least two listed nails `a, …, b` survive and a three-state
decoder (`decode`) read on the substituted word recovers the original word with the same
nails removed and `z` kept; it needs no hypothesis on the input (`reflect`).
-/

namespace PictureHanging

open FreeGroup

section Decoder

variable {α : Type} [DecidableEq α]

/-- The same substitution on `Option α`, the discarded nail being `none`. -/
def puncture (L : List α) : FreeGroup (Option α) →* FreeGroup α :=
  FreeGroup.lift fun
    | none => (L.map FreeGroup.of).prod
    | some i => if i ∈ L then FreeGroup.of i * FreeGroup.of i else FreeGroup.of i

/-- States of the decoder. -/
inductive St | base | path | extra
  deriving DecidableEq

open St

/-- The state change of a listed letter: `a`, `b` swap `base` and `path`, the other listed
letters swap `base` and `extra`. -/
def stFlip (p : Prop) [Decidable p] : St → St :=
  if p then fun | base => path | path => base | extra => extra
  else fun | base => extra | path => path | extra => base

theorem stFlip_stFlip (p : Prop) [Decidable p] (s : St) : stFlip p (stFlip p s) = s := by
  cases s <;> by_cases h : p <;> simp [stFlip, h]

/-- What a listed letter `i` emits from each state (`b` is the last surviving listed
nail; `none` stands for the discarded nail). -/
def stLabel (b i : α) : St → FreeGroup (Option α)
  | base => if i = b then of none else of (some i)
  | path => if i = b then of (some i) * (of none)⁻¹ else 1
  | extra => 1

/-- One listed letter acting on (state, output). -/
def decStep (a b i : α) : Equiv.Perm (St × FreeGroup (Option α)) where
  toFun x := (stFlip (i = a ∨ i = b) x.1, stLabel b i x.1 * x.2)
  invFun x := let t := stFlip (i = a ∨ i = b) x.1
              (t, (stLabel b i t)⁻¹ * x.2)
  left_inv := by intro x; simp [stFlip_stFlip]
  right_inv := by intro x; simp [stFlip_stFlip]

/-- The decoder as an action of the free group (read right to left). -/
def decode (L : List α) (a b : α) : FreeGroup α →* Equiv.Perm (St × FreeGroup (Option α)) :=
  FreeGroup.lift fun i => if i ∈ L then decStep a b i else
    { toFun := fun x => (x.1, of (some i) * x.2)
      invFun := fun x => (x.1, (of (some i))⁻¹ * x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }

lemma decode_twice (L : List α) (a b i : α) (hi : i ∈ L) (g : FreeGroup (Option α)) :
    decode L a b (of i * of i) (base, g) = (base, of (some i) * g) := by
  by_cases hb : i = b
  · subst i; simp [decode, hi, decStep, stFlip, stLabel]
  · by_cases ha : i = a
    · subst i; simp [decode, hi, decStep, stFlip, stLabel, hb]
    · simp [decode, hi, decStep, stFlip, stLabel, hb, ha]

lemma decode_mid (L M : List α) (a b : α) (h : ∀ i ∈ M, i ∈ L) (ha : a ∉ M) (hb : b ∉ M)
    (g : FreeGroup (Option α)) :
    decode L a b (M.map of).prod (path, g) = (path, g) := by
  induction M with
  | nil => simp
  | cons i M ih =>
    simp only [List.mem_cons, not_or] at ha hb
    have h' := ih (fun j hj => h j (by simp [hj])) ha.2 hb.2
    rw [List.map_cons, List.prod_cons, _root_.map_mul, Equiv.Perm.mul_apply, h']
    simp [decode, h i (by simp), decStep, stFlip, stLabel, Ne.symm ha.1, Ne.symm hb.1]

lemma decode_product (L M : List α) (a b : α) (h : ∀ i ∈ a :: (M ++ [b]), i ∈ L)
    (hn : (a :: (M ++ [b])).Nodup) (g : FreeGroup (Option α)) :
    decode L a b ((a :: (M ++ [b])).map of).prod (base, g) = (base, of none * g) := by
  have ha : a ∈ L := h a (by simp)
  have hb : b ∈ L := h b (by simp)
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or,
    List.nodup_append] at hn
  have nb : b ∉ M := fun hm => hn.2.2.2 b hm b (by simp) rfl
  have hh : ∀ i ∈ M, i ∈ L := fun i hi => h i (by simp [hi])
  have endb : decode L a b (of b) (base, g) = (path, of none * g) := by
    simp [decode, hb, decStep, stFlip, stLabel]
  rw [List.map_cons, List.map_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, _root_.map_mul, _root_.map_mul,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, endb, decode_mid L M a b hh hn.1.1 nb]
  simp [decode, ha, decStep, stFlip, stLabel, hn.1.2]

lemma removeNails_prod (L : List α) (s : Finset α) :
    removeNails s (L.map of).prod = ((L.filter (· ∉ s)).map of).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases h : i ∈ s <;> simp [removeNails] at ih ⊢ <;> simp [h, ih]

lemma surviving (L : List α) (s : Finset α) (hn : L.Nodup) (hl : s.card + 2 ≤ L.length) :
    ∃ a M b, L.filter (· ∉ s) = a :: (M ++ [b]) := by
  have he : (L.filter (· ∉ s)).toFinset = L.toFinset \ s := by ext; simp
  have hh := Finset.card_sdiff_add_card_inter L.toFinset s
  rw [← he, List.toFinset_card_of_nodup (hn.filter _), List.toFinset_card_of_nodup hn] at hh
  have hle : (L.toFinset ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have ht : 2 ≤ (L.filter (· ∉ s)).length := by omega
  generalize L.filter (· ∉ s) = l at ht ⊢
  cases l with
  | nil => simp at ht
  | cons a t =>
    have ht' : t ≠ [] := by intro h; simp [h] at ht
    exact ⟨a, t.dropLast, t.getLast ht', by rw [List.dropLast_append_getLast]⟩

/-- The old nails `s`, seen as nails of `Option α`. -/
def retained (s : Finset α) : Finset (Option α) := s.map Function.Embedding.some

omit [DecidableEq α] in
lemma tracking (F : FreeGroup (Option α) →* Equiv.Perm (St × FreeGroup (Option α)))
    (E : FreeGroup (Option α) →* FreeGroup (Option α))
    (h : ∀ i g, F (of i) (base, g) = (base, E (of i) * g))
    (w : FreeGroup (Option α)) : ∀ g, F w (base, g) = (base, E w * g) := by
  induction w using FreeGroup.induction_on with
  | one => intro g; simp
  | of i => exact h i
  | inv_of i ih =>
    intro g
    rw [_root_.map_inv, _root_.map_inv]
    apply (F (of i)).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ih, mul_inv_cancel_left]
  | mul x y hx hy =>
    intro g
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]

/-- **Reflection lemma** (no hypothesis on `w`): if fewer than `|L| - 1` old nails are
removed and the substituted word dies, then `w` itself dies with the same old nails
removed and the discarded nail kept. -/
theorem reflect (L : List α) (s : Finset α) (hn : L.Nodup) (hl : s.card + 2 ≤ L.length)
    (w : FreeGroup (Option α)) (h : removeNails s (puncture L w) = 1) :
    removeNails (retained s) w = 1 := by
  obtain ⟨a, M, b, he⟩ := surviving L s hn hl
  let F := (decode L a b).comp ((removeNails s).comp (puncture L))
  have hh : ∀ i g, F (of i) (base, g) = (base, removeNails (retained s) (of i) * g) := by
    intro i g
    simp only [F, MonoidHom.comp_apply, puncture, lift_apply_of]
    cases i with
    | none =>
      rw [removeNails_prod, he]
      have hd := hn.filter (fun i => decide (i ∉ s))
      rw [he] at hd
      have hsub : ∀ i ∈ a :: (M ++ [b]), i ∈ L := by
        intro i hi
        rw [← he] at hi
        exact (List.mem_filter.mp hi).1
      rw [decode_product L M a b hsub hd]
      simp [removeNails, retained]
    | some i =>
      by_cases his : i ∈ s
      · by_cases hi : i ∈ L <;> simp [removeNails, retained, his, hi]
      · by_cases hi : i ∈ L
        · simpa [hi, removeNails, retained, his] using decode_twice L a b i hi g
        · simp [hi, removeNails, retained, his, decode]
  have hw := tracking F (removeNails (retained s)) hh w 1
  have hh' : F w = 1 := by simp [F, h]
  rw [hh', mul_one] at hw
  exact (congrArg Prod.snd hw).symm

/-- Removal commutes with the substitution: removing old nails `s` after substituting
factors through removing them (with the discarded nail kept) before. -/
theorem removeNails_puncture (L : List α) (s : Finset α) (w : FreeGroup (Option α)) :
    removeNails s (puncture L w) = removeNails s (puncture L (removeNails (retained s) w)) := by
  have he : (removeNails s).comp (puncture L) =
      ((removeNails s).comp (puncture L)).comp (removeNails (retained s)) := by
    apply FreeGroup.ext_hom
    intro i
    cases i with
    | none => simp [retained, removeNails, puncture]
    | some i =>
      by_cases hi : i ∈ s <;> by_cases hj : i ∈ L <;>
        simp [retained, removeNails, puncture, hi, hj]
  exact DFunLike.congr_fun he w

/-- The substitution preserves the threshold `k` for removals of old nails, assuming only
the threshold behaviour of `w` on removals that keep the discarded nail. -/
theorem puncture_threshold {k : ℕ} {w : FreeGroup (Option α)} (L : List α) (hn : L.Nodup)
    (hl : k + 1 ≤ L.length)
    (hw : ∀ s : Finset α, removeNails (retained s) w = 1 ↔ k ≤ s.card) :
    ∀ s : Finset α, removeNails s (puncture L w) = 1 ↔ k ≤ s.card := by
  intro s
  constructor
  · intro h
    by_contra hn'
    exact hn' ((hw s).mp (reflect L s hn (by omega) w h))
  · intro h
    rw [removeNails_puncture, (hw s).mpr h, _root_.map_one, _root_.map_one]

end Decoder

section Basics

variable {α : Type*} [DecidableEq α]

lemma removeNails_of (S : Finset α) (i : α) :
    removeNails S (of i) = if i ∈ S then 1 else of i := by
  simp [removeNails]

lemma removeNails_empty (w : FreeGroup α) : removeNails ∅ w = w := by
  have : removeNails (∅ : Finset α) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; simp [removeNails]
  rw [this]; rfl

/-- Removing more nails factors through removing fewer. -/
lemma removeNails_of_subset {T S : Finset α} (hTS : T ⊆ S) (w : FreeGroup α) :
    removeNails S w = removeNails S (removeNails T w) := by
  have : removeNails S = (removeNails S).comp (removeNails T) := by
    apply FreeGroup.ext_hom; intro i
    by_cases hi : i ∈ T
    · simp [removeNails, hi, hTS hi]
    · simp [removeNails, hi]
  exact DFunLike.congr_fun this w

/-- The literal definition (a)(b)(c) is the "iff" form `w|S = 0 ↔ |S| ≥ k` with `k ≥ 1`. -/
theorem isSolution_iff {k : ℕ} {w : FreeGroup α} :
    IsSolution k w ↔ 1 ≤ k ∧ ∀ S : Finset α, removeNails S w = 1 ↔ k ≤ S.card := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have h0 : k = 0 := by omega
      exact ha (by simpa [removeNails_empty] using hb ∅ (by simp [h0]))
    · intro S
      constructor
      · intro h; by_contra hlt; exact hc S (by omega) h
      · intro h
        obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
        rw [removeNails_of_subset hTS, hb T hT, _root_.map_one]
  · rintro ⟨hk, h⟩
    refine ⟨?_, fun S hS => (h S).mpr hS.ge, fun S hS => fun h' => by
      have := (h S).mp h'; omega⟩
    intro h1
    have := (h ∅).mp (by rw [removeNails_empty, h1])
    simp at this; omega

/-- Renaming nails by an equivalence commutes with removal. -/
lemma removeNails_map {β : Type*} [DecidableEq β] (e : α ≃ β) (S : Finset β)
    (w : FreeGroup α) :
    removeNails S (FreeGroup.map e w) = FreeGroup.map e (removeNails (S.map e.symm.toEmbedding) w) := by
  have : (removeNails S).comp (FreeGroup.map e) =
      (FreeGroup.map e).comp (removeNails (S.map e.symm.toEmbedding)) := by
    apply FreeGroup.ext_hom; intro i
    by_cases hi : e i ∈ S
    · have : i ∈ S.map e.symm.toEmbedding := by
        simp only [Finset.mem_map_equiv, Equiv.symm_symm]; exact hi
      simp [removeNails, hi]
    · have : i ∉ S.map e.symm.toEmbedding := by
        simp only [Finset.mem_map_equiv, Equiv.symm_symm]; exact hi
      simp [removeNails, hi]
  exact DFunLike.congr_fun this w

omit [DecidableEq α] in
lemma map_equiv_eq_one {β : Type*} (e : α ≃ β) (x : FreeGroup α) :
    FreeGroup.map e x = 1 ↔ x = 1 := by
  constructor
  · intro h
    apply FreeGroup.map_injective e.injective
    rw [h, _root_.map_one]
  · rintro rfl; simp

end Basics

section FinVersion

variable {n : ℕ}

lemma punctureHom_eq (z : Fin (n + 1)) (L : List (Fin n)) (w : FreeGroup (Fin (n + 1))) :
    punctureHom z L w = puncture L (FreeGroup.map (finSuccEquiv' z) w) := by
  have : punctureHom z L = (puncture L).comp (FreeGroup.map (finSuccEquiv' z)) := by
    apply FreeGroup.ext_hom; intro j
    simp only [punctureHom, lift_apply_of, MonoidHom.comp_apply, map.of]
    cases finSuccEquiv' z j <;> simp [puncture]
  exact DFunLike.congr_fun this w

/-- **Question 6, the operation.** -/
theorem puncture_statement : PunctureStatement := by
  intro n k z L hn hl w hw
  rw [isSolution_iff] at hw ⊢
  refine ⟨hw.1, ?_⟩
  rw [punctureHom_eq]
  apply puncture_threshold L hn (by omega)
  intro s
  rw [removeNails_map, map_equiv_eq_one, hw.2]
  simp [retained]

end FinVersion

section Length

variable {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β]

/-- Number of letters of the reduced word of `x` on nail `j`. -/
def occ (j : α) (x : FreeGroup α) : ℕ := x.toWord.countP fun p => p.1 = j

omit [DecidableEq α] [DecidableEq β] in
lemma mk_single_false (a : α) : mk [(a, false)] = (of a)⁻¹ := by
  show _ = (mk [(a, true)])⁻¹
  rw [FreeGroup.inv_mk]; rfl

omit [DecidableEq α] in
lemma norm_hom_mk_le (φ : FreeGroup α →* FreeGroup β) :
    ∀ L : List (α × Bool), norm (φ (mk L)) ≤ (L.map fun p => norm (φ (of p.1))).sum
  | [] => by simp [← FreeGroup.one_eq_mk]
  | p :: L => by
    have hsplit : mk (p :: L) = mk [p] * mk L := by rw [FreeGroup.mul_mk]; rfl
    have hp : norm (φ (mk [p])) = norm (φ (of p.1)) := by
      obtain ⟨a, b⟩ := p
      cases b
      · rw [mk_single_false, _root_.map_inv, norm_inv_eq]
      · rfl
    rw [hsplit, _root_.map_mul, List.map_cons, List.sum_cons, ← hp]
    exact (norm_mul_le _ _).trans (Nat.add_le_add_left (norm_hom_mk_le φ L) _)

/-- The length of an image is at most the sum of the lengths of the images of the letters
of the reduced word. -/
lemma norm_hom_le (φ : FreeGroup α →* FreeGroup β) (x : FreeGroup α) :
    norm (φ x) ≤ (x.toWord.map fun p => norm (φ (of p.1))).sum := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
  exact norm_hom_mk_le φ _

lemma sum_map_fst_eq [Fintype α] (f : α → ℕ) :
    ∀ L : List (α × Bool),
      (L.map fun p => f p.1).sum = ∑ j, f j * L.countP (fun p => p.1 = j)
  | [] => by simp
  | p :: L => by
    rw [List.map_cons, List.sum_cons, sum_map_fst_eq f L]
    simp only [List.countP_cons, decide_eq_true_eq, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    omega

lemma norm_eq_sum_occ [Fintype α] (x : FreeGroup α) : norm x = ∑ j, occ j x := by
  have := sum_map_fst_eq (fun _ : α => 1) x.toWord
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, one_mul] at this
  exact this

lemma norm_hom_le_occ [Fintype α] (φ : FreeGroup α →* FreeGroup β) (x : FreeGroup α) :
    norm (φ x) ≤ ∑ j, norm (φ (of j)) * occ j x :=
  (norm_hom_le φ x).trans (le_of_eq (sum_map_fst_eq (fun j => norm (φ (of j))) x.toWord))

lemma norm_list_prod_le (L : List α) : norm (L.map of).prod ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (norm_mul_le _ _).trans (by rw [norm_of]; omega)

/-- A nail that does not occur in the reduced word of `x` can be removed for free. -/
lemma removeNails_singleton_of_occ_eq_zero (j : α) (x : FreeGroup α) (h : occ j x = 0) :
    removeNails {j} x = x := by
  have key : ∀ L : List (α × Bool), (∀ p ∈ L, p.1 ≠ j) → removeNails {j} (mk L) = mk L := by
    intro L
    induction L with
    | nil => intro _; simp [← FreeGroup.one_eq_mk]
    | cons p L ih =>
      intro hL
      have hsplit : mk (p :: L) = mk [p] * mk L := by rw [FreeGroup.mul_mk]; rfl
      have hp : removeNails {j} (mk [p]) = mk [p] := by
        obtain ⟨a, b⟩ := p
        have ha : a ≠ j := hL (a, b) (by simp)
        cases b
        · rw [mk_single_false, _root_.map_inv, removeNails_of]; simp [ha]
        · change removeNails {j} (of a) = of a
          rw [removeNails_of]; simp [ha]
      rw [hsplit, _root_.map_mul, hp, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
  have hx : ∀ p ∈ x.toWord, p.1 ≠ j := by
    intro p hp hpj
    have : 0 < occ j x := List.countP_pos_iff.mpr ⟨p, hp, by simp [hpj]⟩
    omega
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
  rw [key _ hx, FreeGroup.mk_toWord]

lemma removeNails_insert (j : α) (S : Finset α) (x : FreeGroup α) :
    removeNails (insert j S) x = removeNails S (removeNails {j} x) := by
  have : removeNails (insert j S) = (removeNails S).comp (removeNails {j}) := by
    apply FreeGroup.ext_hom; intro i
    by_cases hi : i = j
    · subst hi; simp [removeNails]
    · by_cases hiS : i ∈ S <;> simp [removeNails, hi, hiS]
  exact DFunLike.congr_fun this x

/-- In a solution with `1 ≤ k ≤ |α|`, every nail occurs. -/
lemma occ_pos_of_isSolution [Fintype α] {k : ℕ} {w : FreeGroup α} (hw : IsSolution k w)
    (hk : k ≤ Fintype.card α) (j : α) : 0 < occ j w := by
  rw [isSolution_iff] at hw
  by_contra h0
  have h0' : occ j w = 0 := by omega
  have hcard : k - 1 ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  have hjS : j ∉ S := fun hj => by simpa using hS hj
  have h1 : removeNails (insert j S) w = 1 := by
    rw [hw.2]; rw [Finset.card_insert_of_notMem hjS]; omega
  have h2 : removeNails (insert j S) w = removeNails S w := by
    rw [removeNails_insert, removeNails_singleton_of_occ_eq_zero j w h0']
  rw [h2, hw.2] at h1
  omega

end Length

section Averaging

/-- Among `N` nails some `t` of them carry at most a `t/N` share of the letters, and
(`light_member`) the lightest of those carries at most a `1/t` share of that. -/
lemma exists_light_subset {γ : Type*} [Fintype γ] [DecidableEq γ] (m : γ → ℕ) {t : ℕ}
    (ht : t ≤ Fintype.card γ) :
    ∃ T : Finset γ, T.card = t ∧ Fintype.card γ * ∑ i ∈ T, m i ≤ t * ∑ i, m i := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.univ.powersetCard t)
    (fun T => ∑ i ∈ T, m i) (Finset.powersetCard_nonempty.mpr (by simpa using ht))
  rw [Finset.mem_powersetCard] at hT
  refine ⟨T, hT.2, ?_⟩
  have swap : ∀ i ∈ T, ∀ j ∉ T, m i ≤ m j := by
    intro i hi j hj
    by_contra hlt
    push Not at hlt
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hmem : insert j (T.erase i) ∈ Finset.univ.powersetCard t := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp [hj]), Finset.card_erase_of_mem hi]
      omega
    have h1 := hmin _ hmem
    rw [Finset.sum_insert (by simp [hj]), ← Finset.add_sum_erase T m hi] at h1
    omega
  have key : ∑ i ∈ T, ∑ _j ∈ Tᶜ, m i ≤ ∑ _i ∈ T, ∑ j ∈ Tᶜ, m j :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      swap i hi j (Finset.mem_compl.mp hj)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_compl] at key
  rw [← Finset.mul_sum] at key
  have htot := Finset.sum_add_sum_compl T m
  rw [hT.2] at key
  generalize ∑ i ∈ T, m i = A at key htot ⊢
  generalize ∑ i ∈ Tᶜ, m i = B at key htot ⊢
  rw [← htot]
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card γ = t + d := ⟨Fintype.card γ - t, by omega⟩
  rw [hd] at key ⊢
  rw [show t + d - t = d by omega] at key
  nlinarith [key]

lemma light_member {γ : Type*} (m : γ → ℕ) (T : Finset γ) (hT : T.Nonempty) :
    ∃ z ∈ T, T.card * m z ≤ ∑ i ∈ T, m i := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image T m hT
  exact ⟨z, hz, by simpa using Finset.card_nsmul_le_sum T m (m z) hmin⟩

end Averaging

section Question6

variable {n : ℕ}

lemma positive_prod {α : Type} [DecidableEq α] (L : List α) (hn : L.Nodup) :
    (L.map of).prod = (1 : FreeGroup α) ↔ L = [] := by
  cases L with
  | nil => simp
  | cons i L =>
    have hi := hn.notMem
    have hnil : L.filter (· ∉ L.toFinset) = [] := by simp
    constructor
    · intro h
      have hh := congrArg (removeNails L.toFinset) h
      rw [List.map_cons, List.prod_cons, _root_.map_mul, removeNails_prod, hnil] at hh
      simp [removeNails, hi, of_ne_one] at hh
    · simp

/-- Proposition 1 of the source: `1 + 2 + ⋯ + n` solves n-out-of-n. -/
theorem allNails_isSolution (hn : 1 ≤ n) :
    IsSolution n (((List.finRange n).map of).prod : FreeGroup (Fin n)) := by
  rw [isSolution_iff]
  refine ⟨hn, fun S => ?_⟩
  rw [removeNails_prod, positive_prod _ ((List.nodup_finRange n).filter _)]
  constructor
  · intro h
    have hh : (Finset.univ : Finset (Fin n)) ⊆ S := by
      intro i _
      by_contra hi
      have hm : i ∈ (List.finRange n).filter (· ∉ S) := by simp [hi]
      rw [h] at hm; simp at hm
    simpa using Finset.card_le_card hh
  · intro h
    have hs : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
    simp [hs]

/-- Cost of one letter under `punctureHom z L` when `L` lists the nails of `T ∖ {z}`. -/
lemma norm_punctureHom_of_le (z : Fin (n + 1)) (T : Finset (Fin (n + 1))) (hzT : z ∈ T) (k : ℕ)
    (hlen : ((Finset.univ.filter fun i : Fin n => z.succAbove i ∈ T).toList).length ≤ k + 2)
    (j : Fin (n + 1)) :
    norm (punctureHom z (Finset.univ.filter fun i : Fin n => z.succAbove i ∈ T).toList (of j))
      ≤ 1 + (if j ∈ T then 1 else 0) + (if j = z then k else 0) := by
  set L := (Finset.univ.filter fun i : Fin n => z.succAbove i ∈ T).toList
  by_cases hjz : j = z
  · subst hjz
    simp only [punctureHom, lift_apply_of, finSuccEquiv'_at, ite_true, hzT]
    have := norm_list_prod_le L
    omega
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjz
    simp only [punctureHom, lift_apply_of, finSuccEquiv'_succAbove, hjz, ite_false]
    have hmem : i ∈ L ↔ z.succAbove i ∈ T := by simp [L]
    by_cases hi : z.succAbove i ∈ T
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem.mpr hi)), ite_eq_left_of_eq_true _ _ (eq_true hi)]
      have := norm_mul_le (of i) (of i)
      rw [norm_of] at this
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi (hmem.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hi), norm_of]

lemma length_filter_succAbove (z : Fin (n + 1)) (T : Finset (Fin (n + 1))) (hz : z ∈ T) :
    ((Finset.univ.filter fun i : Fin n => z.succAbove i ∈ T).toList).length = T.card - 1 := by
  rw [Finset.length_toList, ← Finset.card_erase_of_mem hz]
  apply Finset.card_bij (fun i _ => z.succAbove i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne z i, hi⟩
  · intro i _ i' _ h; exact Fin.succAbove_right_injective h
  · intro j hj
    obtain ⟨hjz, hjT⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjz
    exact ⟨i, by simpa using hjT, rfl⟩

/-- **Question 6 with the length bound** `(n+1)|w'| ≤ (n+2k+2)|w|`. -/
theorem question6 : Question6Statement := by
  intro n k hkn w hw
  have hk1 : 1 ≤ k := (isSolution_iff.mp hw).1
  have hocc := occ_pos_of_isSolution hw (by simp; omega)
  have hW : norm w = ∑ j, occ j w := norm_eq_sum_occ w
  rcases Nat.lt_or_ge k n with hlt | hge
  · -- the substitution, with the lightest nail discarded and the next `k+1` listed
    obtain ⟨T, hTc, hTw⟩ := exists_light_subset (fun j => occ j w)
      (t := k + 2) (by simp; omega)
    obtain ⟨z, hzT, hz⟩ := light_member (fun j => occ j w) T
      (Finset.card_pos.mp (by omega))
    set L := (Finset.univ.filter fun i : Fin n => z.succAbove i ∈ T).toList with hL
    have hLlen : L.length = k + 1 := by
      rw [hL, length_filter_succAbove z T hzT]; omega
    have hLnd : L.Nodup := Finset.nodup_toList _
    refine ⟨punctureHom z L w, puncture_statement n k z L hLnd hLlen w hw, ?_,
      fun _ => ⟨z, L, hLnd, hLlen, rfl⟩⟩
    have hcost := norm_hom_le_occ (punctureHom z L) w
    have hcost' : norm (punctureHom z L w) ≤
        ∑ j, (1 + (if j ∈ T then 1 else 0) + (if j = z then k - 1 else 0)) * occ j w :=
      hcost.trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _
        (norm_punctureHom_of_le z T hzT (k - 1) (show L.length ≤ k - 1 + 2 by omega) j))
    have hsplit : ∑ j, (1 + (if j ∈ T then 1 else 0) + (if j = z then k - 1 else 0)) * occ j w
        = ∑ j, occ j w + ∑ j ∈ T, occ j w + (k - 1) * occ z w := by
      simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit, ← hW] at hcost'
    rw [Fintype.card_fin] at hTw
    rw [hTc] at hz
    rw [← hW] at hTw
    generalize ∑ j ∈ T, occ j w = A at hTw hz hcost'
    generalize norm (punctureHom z L w) = P at hcost' ⊢
    generalize norm w = W at hTw hcost' ⊢
    generalize occ z w = o at hz hcost'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hcost'
    -- (k'+3) * ((n+1)A + k'(n+1)o) ≤ (2k'+3)(n+1)A ≤ (2k'+3)(k'+3)W
    have e1 : (k' + 3) * ((n + 1) * A + k' * (n + 1) * o) ≤ (k' + 3) * ((2 * k' + 3) * W) := by
      nlinarith [Nat.mul_le_mul_left (2 * k' + 3) hTw, Nat.mul_le_mul_left (k' * (n + 1)) hz]
    have e2 := Nat.le_of_mul_le_mul_left e1 (by omega)
    nlinarith [e2, Nat.mul_le_mul_left (n + 1) hcost']
  · -- `k = n`: Proposition 1's word
    have hkn' : k = n := le_antisymm hkn hge
    subst hkn'
    refine ⟨((List.finRange k).map of).prod, allNails_isSolution hk1, ?_, fun h => absurd h (by omega)⟩
    have h1 : norm (((List.finRange k).map of).prod : FreeGroup (Fin k)) ≤ k := by
      simpa using norm_list_prod_le (List.finRange k)
    have h2 : k + 1 ≤ norm w := by
      rw [hW]
      have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := fun j => occ j w)
        fun j _ => hocc j
      simpa using this
    nlinarith

end Question6

section TopNoHom

variable {α : Type*} [DecidableEq α]

/-- Exponent sum of the nail `j`. -/
def expSum (j : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = j then Multiplicative.ofAdd 1 else 1

lemma removeNails_erase_univ [Fintype α] (j : α) (x : FreeGroup α) :
    removeNails (Finset.univ.erase j) x = of j ^ Multiplicative.toAdd (expSum j x) := by
  have : removeNails (Finset.univ.erase j) =
      (zpowersHom (FreeGroup α) (of j)).comp (expSum j) := by
    apply FreeGroup.ext_hom; intro i
    by_cases h : i = j
    · subst h; simp [removeNails, expSum]
    · simp [removeNails, expSum, h]
  rw [this]; rfl

lemma expSum_removeNails (j : α) (S : Finset α) (hj : j ∉ S) (x : FreeGroup α) :
    expSum j (removeNails S x) = expSum j x := by
  have : (expSum j).comp (removeNails S) = expSum j := by
    apply FreeGroup.ext_hom; intro i
    by_cases hi : i ∈ S
    · have : i ≠ j := fun h => hj (h ▸ hi)
      simp [removeNails, expSum, hi, this]
    · simp [removeNails, hi]
  exact DFunLike.congr_fun this x

/-- A homomorphism to a commutative group kills every word with all exponent sums zero. -/
lemma hom_comm_eq_one [Fintype α] {H : Type*} [CommGroup H] (ψ : FreeGroup α →* H)
    (x : FreeGroup α) (hx : ∀ i, expSum i x = 1) : ψ x = 1 := by
  have : ψ = ∏ i, (zpowersHom H (ψ (of i))).comp (expSum i) := by
    apply FreeGroup.ext_hom; intro j
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single j
      (fun b _ hb => by simp [expSum, Ne.symm hb]) (by simp)]
    simp [expSum]
  rw [this, MonoidHom.finsetProd_apply]
  simp [hx]

/-- **At `k = n` no homomorphism works.** -/
theorem top_no_hom : TopNoHomStatement := by
  intro n φ w hw hw'
  have hn : 1 ≤ n := (isSolution_iff.mp hw).1
  have hzero : ∀ i, expSum i w = 1 := by
    intro i
    have h1 : removeNails (Finset.univ.erase i) w = 1 := by
      rw [(isSolution_iff.mp hw).2]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [← expSum_removeNails i _ (Finset.notMem_erase i _) w, h1, _root_.map_one]
  let j : Fin n := ⟨0, hn⟩
  have h2 : removeNails (Finset.univ.erase j) (φ w) ≠ 1 := by
    intro h
    have := ((isSolution_iff.mp hw').2 _).mp h
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    simp at this; omega
  apply h2
  have h3 := hom_comm_eq_one ((expSum j).comp φ) w hzero
  rw [MonoidHom.comp_apply] at h3
  rw [removeNails_erase_univ, h3]
  simp

end TopNoHom

end PictureHanging
