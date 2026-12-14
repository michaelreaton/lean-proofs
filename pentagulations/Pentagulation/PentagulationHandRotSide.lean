import Pentagulation.PentagulationLowerCutRegion
import Pentagulation.PentagulationLowerLeafArc

/-!
# Rotation indices and the sides of a fence

Around a vertex the darts are visited by the rotation `next ∘ reverse`.
Along this rotation the mod-2 face potential of a fence side changes exactly
at the darts of the fence seam. This file records the resulting formula and
its consequences: the potential is constant around a vertex off the fence,
and constant along walks that avoid the fence vertices. The disk argument
these lemmas serve follows Kabenyuk, *Minimal pentagulations of n-gons*,
arXiv:2412.09161v1, §3.
-/

namespace Pentagulation.Hand.Geo

open LowerBridge LowerBridge.Disk
open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

/-- The rotation around a vertex. -/
def rot : D → D := K.next ∘ K.reverse

/-- The rotation as a permutation. -/
def rotPerm : Equiv.Perm D := K.reverse.trans K.next

theorem coe_rotPerm : ⇑(rotPerm K) = rot K := rfl

theorem rot_tail (d : D) : K.tail (rot K d) = K.tail d :=
  (K.facial_step _).trans (congrArg K.tail (K.reverse_involutive d))

theorem iterate_rot_tail (d : D) (j : ℕ) : K.tail ((rot K)^[j] d) = K.tail d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', rot_tail, ih]

theorem rot_injective : Function.Injective (rot K) := (rotPerm K).injective

/-- Rotation period at a dart. -/
noncomputable def period (a : D) : ℕ := Function.minimalPeriod (rot K) a

theorem period_pos (a : D) : 0 < period K a := by
  have hper : Function.IsPeriodicPt (rot K) (orderOf (rotPerm K)) a := by
    change ((rot K)^[orderOf (rotPerm K)]) a = a
    rw [← coe_rotPerm, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact hper.minimalPeriod_pos (orderOf_pos (rotPerm K))

theorem iterate_period (a : D) : (rot K)^[period K a] a = a :=
  Function.iterate_minimalPeriod

theorem iterate_inj {a : D} {i j : ℕ} (hi : i < period K a) (hj : j < period K a)
    (h : (rot K)^[i] a = (rot K)^[j] a) : i = j :=
  Function.iterate_injOn_Iio_minimalPeriod hi hj h

theorem exists_iterate {a d : D} (h : K.tail d = K.tail a) : ∃ j, (rot K)^[j] a = d :=
  K.vertex_orbit a d h.symm

/-- The rotation index of `d` seen from `a` (zero if they are at different vertices). -/
noncomputable def idx (a d : D) : ℕ :=
  if h : ∃ j, (rot K)^[j] a = d then Nat.find h else 0

theorem iterate_idx {a d : D} (h : K.tail d = K.tail a) : (rot K)^[idx K a d] a = d := by
  have he := exists_iterate K h
  unfold idx
  rw [dif_pos he]
  exact Nat.find_spec he

theorem idx_lt {a d : D} (h : K.tail d = K.tail a) : idx K a d < period K a := by
  have he := exists_iterate K h
  have hm : (rot K)^[idx K a d % period K a] a = d := by
    unfold period
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact iterate_idx K h
  have hle : idx K a d ≤ idx K a d % period K a := by
    unfold idx at hm ⊢
    rw [dif_pos he] at hm ⊢
    exact Nat.find_min' he hm
  exact lt_of_le_of_lt hle (Nat.mod_lt _ (period_pos K a))

theorem idx_eq_of_iterate {a d : D} {j : ℕ} (hj : j < period K a) (h : (rot K)^[j] a = d) :
    idx K a d = j := by
  have ht : K.tail d = K.tail a := h ▸ iterate_rot_tail K a j
  exact iterate_inj K (idx_lt K ht) hj ((iterate_idx K ht).trans h.symm)

theorem idx_self (a : D) : idx K a a = 0 := idx_eq_of_iterate K (period_pos K a) rfl

theorem idx_injective {a d e : D} (hd : K.tail d = K.tail a) (he : K.tail e = K.tail a)
    (h : idx K a d = idx K a e) : d = e :=
  (iterate_idx K hd).symm.trans (h ▸ iterate_idx K he)

/-- The dart rotating onto `a` has the largest index. -/
theorem idx_of_rot_eq {a d : D} (h : rot K d = a) : idx K a d = period K a - 1 := by
  have hp := period_pos K a
  apply idx_eq_of_iterate K (by omega)
  apply rot_injective K
  rw [h, ← Function.iterate_succ_apply' (rot K), Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  exact iterate_period K a

theorem idx_le_of_rot_eq {a d e : D} (h : rot K d = a) (he : K.tail e = K.tail a) :
    idx K a e ≤ idx K a d := by
  rw [idx_of_rot_eq K h]
  have := idx_lt K he
  omega

theorem period_le_card (a : D) : period K a ≤ Fintype.card D := by
  have hinj : Set.InjOn (fun j => (rot K)^[j] a) (Finset.range (period K a) : Set ℕ) := by
    intro i hi j hj h
    exact iterate_inj K (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have := Finset.card_le_card_of_injOn (fun j => (rot K)^[j] a)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa using this

section Side

variable {K} {k : ℕ} {C : K.Fence k} (S : Fence.Side C)

private theorem zmod_aux : ∀ a b : ZMod 2, b = a + (a + b) := by decide

theorem value_rot (d : D) :
    S.value (K.face (rot K d)) = S.value (K.face d) + (if C.OnSeam d then 1 else 0) := by
  change S.value (K.face (K.next (K.reverse d))) = _
  rw [K.face_next, S.crosses d]
  exact zmod_aux _ _

theorem value_iterate (a : D) (m : ℕ) :
    S.value (K.face ((rot K)^[m] a)) = S.value (K.face a) +
      ∑ j ∈ Finset.range m, (if C.OnSeam ((rot K)^[j] a) then (1 : ZMod 2) else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', value_rot, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_two (m x y : ℕ) (hxy : x ≠ y) :
    ∑ j ∈ Finset.range m, (if j = x ∨ j = y then (1 : ZMod 2) else 0) =
      (if x < m then 1 else 0) + (if y < m then 1 else 0) := by
  have hsplit : ∀ j, (if j = x ∨ j = y then (1 : ZMod 2) else 0) =
      (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
    intro j
    by_cases h1 : j = x
    · subst h1
      simp [hxy, Ne.symm hxy]
    · by_cases h2 : j = y
      · subst h2
        simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range]

/-- **The potential around a fence vertex.** If the seam darts at the vertex of
`a` are exactly `x ≠ y`, the potential at a dart `t` there is the potential at
`a` plus the number of seam darts strictly before `t` in rotation order. -/
theorem value_at (a x y t : D) (hxy : x ≠ y)
    (hx : K.tail x = K.tail a) (hy : K.tail y = K.tail a) (ht : K.tail t = K.tail a)
    (hseam : ∀ d, K.tail d = K.tail a → (C.OnSeam d ↔ d = x ∨ d = y)) :
    S.value (K.face t) = S.value (K.face a) +
      ((if idx K a x < idx K a t then 1 else 0) + (if idx K a y < idx K a t then 1 else 0)) := by
  have hit := iterate_idx K ht
  have hlt := idx_lt K ht
  conv_lhs => rw [← hit]
  rw [value_iterate]
  congr 1
  rw [← sum_two _ _ _ (fun h => hxy (idx_injective K hx hy h))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < period K a := lt_trans (Finset.mem_range.mp hj) hlt
  have htj : K.tail ((rot K)^[j] a) = K.tail a := iterate_rot_tail K a j
  rw [hseam _ htj]
  have e1 : (rot K)^[j] a = x ↔ j = idx K a x := by
    constructor
    · intro h; exact (idx_eq_of_iterate K hj' h).symm
    · rintro rfl; exact iterate_idx K hx
  have e2 : (rot K)^[j] a = y ↔ j = idx K a y := by
    constructor
    · intro h; exact (idx_eq_of_iterate K hj' h).symm
    · rintro rfl; exact iterate_idx K hy
  simp only [e1, e2]

/-- Off the fence, the potential is the same at all darts of a vertex. -/
theorem value_eq_of_off {d e : D} (h : K.tail d = K.tail e)
    (hoff : K.tail d ∉ Set.range (K.tail ∘ C.dart)) :
    S.value (K.face d) = S.value (K.face e) := by
  obtain ⟨j, hj⟩ := exists_iterate K h.symm
  rw [← hj, value_iterate]
  have hz : ∑ i ∈ Finset.range j, (if C.OnSeam ((rot K)^[i] d) then (1 : ZMod 2) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro hs
    exact hoff ((iterate_rot_tail K d i) ▸ C.onSeam_tail_mem hs)
  rw [hz, add_zero]

/-- The potential is unchanged across an edge whose tail is off the fence. -/
theorem value_reverse_of_off {d : D} (hoff : K.tail d ∉ Set.range (K.tail ∘ C.dart)) :
    S.value (K.face (K.reverse d)) = S.value (K.face d) := by
  have hn : ¬ C.OnSeam d := fun hs => hoff (C.onSeam_tail_mem hs)
  have h := S.crosses d
  rw [if_neg hn] at h
  exact (by decide : ∀ a b : ZMod 2, 0 = a + b → b = a) _ _ h

/-- Walks avoiding the fence vertices preserve the potential of their vertices. -/
theorem value_walk {x y : V}
    (hw : Relation.ReflTransGen
      (fun u w => u ∉ Set.range (K.tail ∘ C.dart) ∧ w ∉ Set.range (K.tail ∘ C.dart) ∧
        ∃ d, K.tail d = u ∧ K.tail (K.reverse d) = w) x y)
    (hx : x ∉ Set.range (K.tail ∘ C.dart)) {dx dy : D} (hdx : K.tail dx = x)
    (hdy : K.tail dy = y) :
    S.value (K.face dx) = S.value (K.face dy) := by
  induction hw generalizing dy with
  | refl => exact value_eq_of_off S (hdx.trans hdy.symm) (hdx ▸ hx)
  | @tail u w _ huw ih =>
    obtain ⟨hu, hw', d, hd, hdw⟩ := huw
    rw [ih hd, ← value_reverse_of_off S (hd ▸ hu)]
    exact value_eq_of_off S (hdw.trans hdy.symm) (hdw ▸ hw')

end Side

end Pentagulation.Hand.Geo
