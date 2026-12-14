import Pentagulation.PentagulationLowerCutRotation

/-!
# Separation along an oriented cycle

The cycle is given by its darts in cyclic order. The face potential separates
the two sides of every edge of the cycle and is constant across other edges.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical
open SphereMap (two_eq_zero)

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

/-- An oriented cycle, specified by its ambient darts in traversal order. -/
structure Fence (k : ℕ) where
  dart : Fin k → D
  tail_inj : Function.Injective (K.tail ∘ dart)
  joins : ∀ i, K.tail (K.reverse (dart i)) = K.tail (dart (finRotate k i))

namespace Fence

variable {K} {k : ℕ} (C : K.Fence k)

theorem dart_injective : Function.Injective C.dart := fun _ _ h => C.tail_inj (congrArg K.tail h)

theorem dart_ne_reverse (hk : 3 ≤ k) (i j : Fin k) : C.dart i ≠ K.reverse (C.dart j) := by
  intro h
  have hij : i = finRotate k j := C.tail_inj ((congrArg K.tail h).trans (C.joins j))
  have hji : j = finRotate k i :=
    C.tail_inj ((congrArg K.tail (K.reverse_involutive (C.dart j)).symm).trans
      ((congrArg (K.tail ∘ K.reverse) h).symm.trans (C.joins i)))
  have hrot : finRotate k (finRotate k i) = i := by
    conv_lhs => rw [← hji, ← hij]
  let : NeZero k := ⟨by omega⟩
  simp only [finRotate_apply, add_assoc] at hrot
  have hh : (1 : Fin k) + 1 = 0 := by
    apply add_left_cancel (a := i)
    simpa only [add_zero] using hrot
  have hb := congrArg Fin.val hh
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hb
  rw [Nat.mod_eq_of_lt (by omega : 2 < k)] at hb
  omega

/-- The directed orientations of the cut are both marked. -/
def OnSeam (d : D) : Prop := d ∈ Set.range C.dart ∨ K.reverse d ∈ Set.range C.dart

theorem onSeam_reverse (d : D) : C.OnSeam (K.reverse d) ↔ C.OnSeam d := by
  unfold OnSeam
  rw [K.reverse_involutive d, or_comm]

theorem onSeam_tail_iff {d : D} {i : Fin k} (ht : K.tail d = K.tail (C.dart i)) :
    C.OnSeam d ↔ d = C.dart i ∨ d = K.reverse (C.dart ((finRotate k).symm i)) := by
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, hj⟩)
    · exact Or.inl (congrArg C.dart (C.tail_inj ht))
    · have hr : d = K.reverse (C.dart j) := by rw [hj, K.reverse_involutive]
      have he : finRotate k j = i := C.tail_inj ((C.joins j).symm.trans
        ((congrArg K.tail hr).symm.trans ht))
      exact Or.inr (hr.trans (congrArg (K.reverse ∘ C.dart) ((finRotate k).eq_symm_apply.mpr he)))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, (K.reverse_involutive _).symm⟩

theorem onSeam_tail_mem {d : D} (h : C.OnSeam d) : K.tail d ∈ Set.range (K.tail ∘ C.dart) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨i, rfl⟩
  · refine ⟨finRotate k i, (C.joins i).symm.trans ?_⟩
    rw [hi, K.reverse_involutive]

theorem face_potential [DecidableEq V] [DecidableEq F] (hk : 3 ≤ k) :
    ∃ side : Option F → ZMod 2, ∀ d,
      (if C.OnSeam d then (1 : ZMod 2) else 0) = side (K.face d) + side (K.face (K.reverse d)) := by
  classical
  let w (d : D) : ZMod 2 := if C.OnSeam d then 1 else 0
  have he : 2 * Fintype.card V + 2 * Fintype.card (Option F) = Fintype.card D + 4 := by
    simpa only [Fintype.card_option] using K.euler
  refine K.rotationData.face_potential he K.face_orbit w (fun d => ?_) (fun u => ?_)
  · simp only [w, Disk.rotationData, C.onSeam_reverse]
  · change (∑ d, if K.tail d = u then w d else 0) = 0
    have hsum : (∑ d, if K.tail d = u then w d else 0) =
        ∑ d ∈ Finset.univ.filter (fun d => K.tail d = u ∧ C.OnSeam d), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : K.tail d = u <;> simp [h, w]
    rw [hsum]
    by_cases h : u ∈ Set.range (K.tail ∘ C.dart)
    · obtain ⟨i, rfl⟩ := h
      have hfilter : Finset.univ.filter (fun d => K.tail d = K.tail (C.dart i) ∧ C.OnSeam d) =
          {C.dart i, K.reverse (C.dart ((finRotate k).symm i))} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · exact fun ⟨ht, hd⟩ => (C.onSeam_tail_iff ht).mp hd
        · intro hd
          have ht : K.tail d = K.tail (C.dart i) := by
            rcases hd with rfl | rfl
            · rfl
            · rw [C.joins, Equiv.apply_symm_apply]
          exact ⟨ht, (C.onSeam_tail_iff ht).mpr hd⟩
      change (∑ d ∈ Finset.univ.filter (fun d => K.tail d = K.tail (C.dart i) ∧ C.OnSeam d),
        (1 : ZMod 2)) = 0
      rw [hfilter, Finset.sum_insert (by simpa using C.dart_ne_reverse hk i ((finRotate k).symm i)),
        Finset.sum_singleton, two_eq_zero]
    · have he : Finset.univ.filter (fun d => K.tail d = u ∧ C.OnSeam d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨ht, hs⟩ : K.tail d = u ∧ C.OnSeam d := by simpa using hd
        exact h (ht ▸ C.onSeam_tail_mem hs)
      simp [he]

private theorem sum_eq_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

private theorem eq_of_ne_of_ne : ∀ a b c : ZMod 2, a ≠ b → a ≠ c → b = c := by decide

private theorem eq_of_iterate_before {α β : Type*} (r : α → α) (value : α → β) (a : α)
    (j : ℕ) (h : ∀ l < j, value (r ((r^[l]) a)) = value ((r^[l]) a)) :
    value ((r^[j]) a) = value a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', h j (Nat.lt_succ_self _)]
    exact ih fun l hl => h l (Nat.lt_succ_of_lt hl)

theorem iterate_avoiding_both {α : Type*} (r : α → α) (a b : α)
    (h : ∃ j, (r^[j]) (r a) = b) :
    ∃ j, (r^[j]) (r a) = b ∧ ∀ l < j, (r^[l]) (r a) ≠ a ∧ (r^[l]) (r a) ≠ b := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun l hl => ⟨?_, ?_⟩⟩
  · intro he
    have hperiod : (r^[l + 1]) (r a) = r a := by rw [Function.iterate_succ_apply', he]
    have hsum : Nat.find h - (l + 1) + (l + 1) = Nat.find h := Nat.sub_add_cancel hl
    have hshort : (r^[Nat.find h - (l + 1)]) (r a) = b := by
      calc
        _ = (r^[Nat.find h - (l + 1)]) ((r^[l + 1]) (r a)) :=
          congrArg (r^[Nat.find h - (l + 1)]) hperiod.symm
        _ = b := by rw [← Function.iterate_add_apply, hsum, Nat.find_spec h]
    have hmin := Nat.find_min' h hshort
    omega
  · exact fun he => (Nat.not_le_of_lt hl) (Nat.find_min' h he)

/-- All forward darts of the fence see the same side. This fixes the orientation
of the side function obtained from the radial complex. -/
theorem face_potential_oriented [DecidableEq V] [DecidableEq F] (hk : 3 ≤ k) :
    ∃ side : Option F → ZMod 2, (∀ d,
      (if C.OnSeam d then (1 : ZMod 2) else 0) = side (K.face d) + side (K.face (K.reverse d))) ∧
      (∀ i, side (K.face (C.dart i)) = 0) := by
  classical
  obtain ⟨side, hs⟩ := C.face_potential hk
  let r : D → D := K.next ∘ K.reverse
  let value (d : D) := side (K.face d)
  have htail (d : D) : K.tail (r d) = K.tail d :=
    (K.facial_step (K.reverse d)).trans (congrArg K.tail (K.reverse_involutive d))
  have hitail (d : D) (j : ℕ) : K.tail ((r^[j]) d) = K.tail d := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', htail, ih]
  have same (d : D) (hd : ¬ C.OnSeam d) : value (r d) = value d := by
    apply (sum_eq_zero_iff ..).mp
    simpa only [value, r, Function.comp_apply, K.face_next, ite_eq_right hd, add_comm]
      using (hs d).symm
  have different (d : D) (hd : C.OnSeam d) : value d ≠ value (r d) := by
    intro he
    have he' := hs d
    rw [ite_eq_left hd] at he'
    change value d = side (K.face (K.next (K.reverse d))) at he
    rw [K.face_next] at he
    change (1 : ZMod 2) = value d + side (K.face (K.reverse d)) at he'
    rw [← he, two_eq_zero] at he'
    exact one_ne_zero he'
  have consecutive (i : Fin k) : value (C.dart (finRotate k i)) = value (C.dart i) := by
    let a := C.dart (finRotate k i)
    let b := K.reverse (C.dart i)
    have hne : a ≠ b := C.dart_ne_reverse hk _ _
    have ht : K.tail a = K.tail b := (C.joins i).symm
    obtain ⟨m, hm⟩ := K.vertex_orbit (r a) b ((htail a).trans ht)
    obtain ⟨j, hj, hj'⟩ := iterate_avoiding_both r a b ⟨m, hm⟩
    have hv : value b = value (r a) := by
      rw [← hj]
      apply eq_of_iterate_before
      intro l hl
      apply same
      have hp : K.tail ((r^[l]) (r a)) = K.tail (C.dart (finRotate k i)) :=
        (hitail ..).trans (htail _)
      intro h
      rcases (C.onSeam_tail_iff hp).mp h with he | he
      · exact (hj' l hl).1 he
      · apply (hj' l hl).2
        simpa only [Equiv.symm_apply_apply] using he
    have ha : value a ≠ value b := by
      rw [hv]
      exact different a (Or.inl ⟨_, rfl⟩)
    have hb : value (C.dart i) ≠ value b := by
      intro he
      have hw := hs (C.dart i)
      change value (C.dart i) = side (K.face b) at he
      have hseam : C.OnSeam (C.dart i) := Or.inl ⟨i, rfl⟩
      simp only [ite_eq_left hseam] at hw
      change (1 : ZMod 2) = value (C.dart i) + side (K.face b) at hw
      rw [← he, two_eq_zero] at hw
      exact one_ne_zero hw
    exact eq_of_ne_of_ne _ _ _ (Ne.symm ha) (Ne.symm hb)
  have hfin (i j : Fin k) : value (C.dart i) = value (C.dart j) := by
    let : NeZero k := ⟨by omega⟩
    have h := congrFun (finCycle_eq_finRotate_iterate (k := j - i)) i
    have he : ((finRotate k)^[((j - i).val)]) i = j := by
      rw [← h, finCycle_apply, add_comm i, sub_add_cancel]
    conv_rhs => rw [← he]
    induction (j - i).val with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', consecutive, ← ih]
  let base : Fin k := ⟨0, by omega⟩
  refine ⟨fun f => side f + value (C.dart base), ?_, ?_⟩
  · intro d
    rw [add_add_add_comm, two_eq_zero, add_zero, hs]
  · intro i
    change value (C.dart i) + value (C.dart base) = 0
    rw [hfin i base, two_eq_zero]

private theorem finRotate_rev (i : Fin k) : finRotate k ((finRotate k i).rev) = i.rev := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  by_cases hi : i = Fin.last n
  · subst i
    simp
  · have hs := coe_finRotate_of_ne_last hi
    have hr : (finRotate (n + 1) i).rev ≠ Fin.last n := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_rev, Fin.val_last] at hh
      omega
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hr, Fin.val_rev, Fin.val_rev]
    omega

def reversed : K.Fence k where
  dart i := K.reverse (C.dart i.rev)
  tail_inj := by
    intro i j h
    have hh := C.tail_inj ((C.joins i.rev).symm.trans (h.trans (C.joins j.rev)))
    exact Fin.rev_injective ((finRotate k).injective hh)
  joins i := by
    rw [K.reverse_involutive, C.joins, finRotate_rev]

theorem range_reversed :
    Set.range C.reversed.dart = {d | K.reverse d ∈ Set.range C.dart} := by
  ext d
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, (K.reverse_involutive _).symm⟩
  · rintro ⟨i, h⟩
    refine ⟨i.rev, ?_⟩
    change K.reverse (C.dart i.rev.rev) = d
    rw [Fin.rev_rev, h, K.reverse_involutive]

theorem onSeam_reversed (d : D) : C.reversed.OnSeam d ↔ C.OnSeam d := by
  unfold OnSeam
  rw [C.range_reversed]
  change (K.reverse d ∈ Set.range C.dart ∨ K.reverse (K.reverse d) ∈ Set.range C.dart) ↔ _
  rw [K.reverse_involutive, or_comm]

theorem range_tail_reversed :
    Set.range (K.tail ∘ C.reversed.dart) = Set.range (K.tail ∘ C.dart) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨finRotate k i.rev, (C.joins i.rev).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨((finRotate k).symm i).rev, ?_⟩
    change K.tail (K.reverse (C.dart (((finRotate k).symm i).rev.rev))) = K.tail (C.dart i)
    rw [Fin.rev_rev, C.joins, Equiv.apply_symm_apply]

end Fence
end Pentagulation.LowerBridge.Disk
