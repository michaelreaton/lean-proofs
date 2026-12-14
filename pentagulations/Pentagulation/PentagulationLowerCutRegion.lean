import Pentagulation.PentagulationLowerCut

/-!
# The rotation system on a side of a cut

A face potential selects the bounded faces of a region. All darts of these
faces are retained, together with the oriented darts of the new outer face.
-/

namespace Pentagulation.LowerBridge.Disk.Fence

open scoped Classical
open SphereMap (two_eq_zero)

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F]
  {K : Disk V D F} {k : ℕ} {C : K.Fence k}

/-- The side whose new outer face follows the forward fence darts. -/
structure Side (C : K.Fence k) where
  value : Option F → ZMod 2
  crosses : ∀ d, (if C.OnSeam d then (1 : ZMod 2) else 0) =
    value (K.face d) + value (K.face (K.reverse d))
  forward : ∀ i, value (K.face (C.dart i)) = 0

namespace Side

variable (S : Side C)

def takes (f : Option F) : Prop := S.value f = 1

def keeps (d : D) : Prop := S.takes (K.face d) ∨ d ∈ Set.range C.dart

def keepsVertex (v : V) : Prop := ∃ d, S.keeps d ∧ K.tail d = v

abbrev Darts := {d // S.keeps d}

abbrev Verts := {v // S.keepsVertex v}

abbrev Faces := {f // S.takes f}

private theorem sum_eq_one : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ↔ b ≠ 1) := by decide
private theorem sum_eq_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

theorem crosses_iff (d : D) :
    (S.takes (K.face d) ↔ ¬ S.takes (K.face (K.reverse d))) ↔ C.OnSeam d := by
  rw [takes, takes, ← sum_eq_one, ← S.crosses]
  split_ifs <;> simp_all

theorem takes_reverse_iff_of_off (d : D) (h : ¬ C.OnSeam d) :
    S.takes (K.face (K.reverse d)) ↔ S.takes (K.face d) := by
  have he := (sum_eq_zero ..).mp (by simpa only [ite_eq_right h] using (S.crosses d).symm)
  simp only [takes, he]

theorem not_takes_forward (i : Fin k) : ¬ S.takes (K.face (C.dart i)) := by
  simp [takes, S.forward]

theorem takes_backward (i : Fin k) : S.takes (K.face (K.reverse (C.dart i))) := by
  have h := (S.crosses_iff (C.dart i)).mpr (Or.inl ⟨i, rfl⟩)
  by_contra hn
  exact S.not_takes_forward i (h.mpr hn)

theorem keeps_reverse (d : D) (h : S.keeps d) : S.keeps (K.reverse d) := by
  by_cases hf : C.OnSeam d
  · rcases hf with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact Or.inl (S.takes_backward i)
    · exact Or.inr ⟨i, hi⟩
  · exact Or.inl ((S.takes_reverse_iff_of_off d hf).mpr
      (h.resolve_right fun he => hf (Or.inl he)))

def reverse : Equiv.Perm S.Darts where
  toFun d := ⟨K.reverse d.val, S.keeps_reverse _ d.property⟩
  invFun d := ⟨K.reverse d.val, S.keeps_reverse _ d.property⟩
  left_inv d := Subtype.ext (K.reverse_involutive d.val)
  right_inv d := Subtype.ext (K.reverse_involutive d.val)

def tail (d : S.Darts) : S.Verts := ⟨K.tail d.val, d.val, d.property, rfl⟩

theorem tail_surjective : Function.Surjective S.tail := by
  rintro ⟨v, d, hd, hv⟩
  exact ⟨⟨d, hd⟩, Subtype.ext hv⟩

def fenceDart (i : Fin k) : S.Darts := ⟨C.dart i, Or.inr ⟨i, rfl⟩⟩

noncomputable def face (d : S.Darts) : Option S.Faces :=
  if h : S.takes (K.face d.val) then some ⟨K.face d.val, h⟩ else none

theorem face_none_iff (d : S.Darts) : S.face d = none ↔ d.val ∈ Set.range C.dart := by
  classical
  constructor
  · intro h
    exact d.property.resolve_left (by simpa [face] using h)
  · rintro ⟨i, hi⟩
    simp [face, ← hi, S.not_takes_forward]

theorem face_some_iff (d : S.Darts) (f : S.Faces) :
    S.face d = some f ↔ K.face d.val = f.val := by
  classical
  unfold face
  by_cases h : S.takes (K.face d.val)
  · simp [h, Subtype.ext_iff]
  · simpa [h] using fun he : K.face d.val = f.val => h (he ▸ f.property)

theorem takes_iff_not_forward (d : S.Darts) :
    S.takes (K.face d.val) ↔ d.val ∉ Set.range C.dart := by
  exact ⟨fun h ⟨i, hi⟩ => S.not_takes_forward i (hi ▸ h), d.property.resolve_right⟩

noncomputable def nextFun (d : S.Darts) : S.Darts :=
  if h : S.takes (K.face d.val) then
    ⟨K.next d.val, Or.inl (by rwa [K.face_next])⟩
  else S.fenceDart (finRotate k (Classical.choose (d.property.resolve_left h)))

theorem nextFun_bounded (d : S.Darts) (h : S.takes (K.face d.val)) :
    (S.nextFun d).val = K.next d.val := by simp [nextFun, h]

theorem nextFun_fence (i : Fin k) : S.nextFun (S.fenceDart i) = S.fenceDart (finRotate k i) := by
  have hn : ¬ S.takes (K.face (S.fenceDart i).val) := S.not_takes_forward i
  unfold nextFun
  rw [dite_eq_right hn]
  congr 2
  apply C.dart_injective
  exact Classical.choose_spec ((S.fenceDart i).property.resolve_left hn)

theorem nextFun_takes_iff (d : S.Darts) :
    S.takes (K.face (S.nextFun d).val) ↔ S.takes (K.face d.val) := by
  by_cases h : S.takes (K.face d.val)
  · simp only [S.nextFun_bounded d h, K.face_next]
  · obtain ⟨i, hi⟩ := d.property.resolve_left h
    have he : d = S.fenceDart i := Subtype.ext hi.symm
    rw [he, S.nextFun_fence]
    exact iff_of_false (S.not_takes_forward _) (S.not_takes_forward _)

theorem nextFun_injective : Function.Injective S.nextFun := by
  intro d e he
  have ht := (S.nextFun_takes_iff d).symm.trans (he ▸ S.nextFun_takes_iff e)
  by_cases hd : S.takes (K.face d.val)
  · apply Subtype.ext
    apply K.next.injective
    simpa only [S.nextFun_bounded d hd, S.nextFun_bounded e (ht.mp hd)] using congrArg Subtype.val he
  · obtain ⟨i, hi⟩ := d.property.resolve_left hd
    obtain ⟨j, hj⟩ := e.property.resolve_left (mt ht.mpr hd)
    have hdi : d = S.fenceDart i := Subtype.ext hi.symm
    have hej : e = S.fenceDart j := Subtype.ext hj.symm
    rw [hdi, hej, S.nextFun_fence, S.nextFun_fence] at he
    rw [hdi, hej, (finRotate k).injective (C.dart_injective (congrArg Subtype.val he))]

noncomputable def next : Equiv.Perm S.Darts :=
  Equiv.ofBijective S.nextFun ⟨S.nextFun_injective, Finite.injective_iff_surjective.mp S.nextFun_injective⟩

theorem next_bounded (d : S.Darts) (h : S.takes (K.face d.val)) :
    (S.next d).val = K.next d.val := S.nextFun_bounded d h

theorem next_fence (i : Fin k) : S.next (S.fenceDart i) = S.fenceDart (finRotate k i) :=
  S.nextFun_fence i

theorem facial_step (d : S.Darts) : S.tail (S.next d) = S.tail (S.reverse d) := by
  apply Subtype.ext
  by_cases h : S.takes (K.face d.val)
  · change K.tail (S.next d).val = K.tail (K.reverse d.val)
    rw [S.next_bounded d h, K.facial_step]
  · obtain ⟨i, hi⟩ := d.property.resolve_left h
    rw [show d = S.fenceDart i from Subtype.ext hi.symm, S.next_fence]
    exact (C.joins i).symm

theorem face_next (d : S.Darts) : S.face (S.next d) = S.face d := by
  cases h : S.face d with
  | none =>
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp h
    rw [show d = S.fenceDart i from Subtype.ext hi.symm, S.next_fence]
    exact (S.face_none_iff _).mpr ⟨_, rfl⟩
  | some f =>
    apply (S.face_some_iff _ _).mpr
    have ht := (S.face_some_iff _ _).mp h
    rw [S.next_bounded d (ht.symm ▸ f.property), K.face_next, ht]

theorem face_surjective (f : S.Faces) : ∃ d, S.face d = some f := by
  obtain ⟨d, hd⟩ := K.rotationData.face_surjective f.val
  change K.face d = f.val at hd
  exact ⟨⟨d, Or.inl (hd.symm ▸ f.property)⟩, (S.face_some_iff ..).mpr hd⟩

theorem face_orbit (d e : S.Darts) (h : S.face d = S.face e) :
    ∃ j : ℕ, (S.next^[j]) d = e := by
  cases hd : S.face d with
  | none =>
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp hd
    obtain ⟨j, hj⟩ := (S.face_none_iff e).mp (h.symm.trans hd)
    have horbit (l : ℕ) : (S.next^[l]) (S.fenceDart i) =
        S.fenceDart ((finRotate k)^[l] i) := by
      induction l with
      | zero => rfl
      | succ l ih => simp only [Function.iterate_succ_apply', ih, S.next_fence]
    let : NeZero k := ⟨i.pos.ne'⟩
    have he : (finRotate k)^[((j - i).val)] i = j := by
      rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm i, sub_add_cancel]
    exact ⟨(j - i).val, by
      rw [show d = S.fenceDart i from Subtype.ext hi.symm, horbit, he]
      exact Subtype.ext hj⟩
  | some f =>
    have ht := (S.face_some_iff d f).mp hd
    obtain ⟨j, hj⟩ := K.face_orbit d.val e.val (ht.trans ((S.face_some_iff e f).mp (h.symm.trans hd)).symm)
    have hface (l : ℕ) : S.face ((S.next^[l]) d) = some f := by
      induction l with
      | zero => exact hd
      | succ l ih => rw [Function.iterate_succ_apply', S.face_next, ih]
    have horbit (l : ℕ) : ((S.next^[l]) d).val = (K.next^[l]) d.val := by
      induction l with
      | zero => rfl
      | succ l ih =>
        simp only [Function.iterate_succ_apply']
        rw [S.next_bounded _ (((S.face_some_iff _ _).mp (hface l)).symm ▸ f.property), ih]
    exact ⟨j, Subtype.ext ((horbit j).trans hj)⟩

theorem face_simple (d e : S.Darts) (h : S.face d = S.face e) (ht : S.tail d = S.tail e) : d = e := by
  apply Subtype.ext
  have ht' : K.tail d.val = K.tail e.val := congrArg Subtype.val ht
  cases hd : S.face d with
  | none =>
    obtain ⟨i, hi⟩ := (S.face_none_iff d).mp hd
    obtain ⟨j, hj⟩ := (S.face_none_iff e).mp (h.symm.trans hd)
    have hij : i = j := C.tail_inj (by simpa only [Function.comp_apply, hi, hj] using ht')
    exact hi.symm.trans ((congrArg C.dart hij).trans hj)
  | some f =>
    exact K.face_simple _ _
      (((S.face_some_iff _ _).mp hd).trans ((S.face_some_iff _ _).mp (h.symm.trans hd)).symm)
      ht'

def rot : D → D := K.next ∘ K.reverse

theorem rot_tail (d : D) : K.tail (rot (K := K) d) = K.tail d :=
  (K.facial_step _).trans (congrArg K.tail (K.reverse_involutive d))

theorem iterate_rot_tail (d : D) (j : ℕ) : K.tail (((rot (K := K))^[j]) d) = K.tail d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', rot_tail, ih]

theorem value_rot_of_off (d : D) (h : ¬ C.OnSeam d) :
    S.value (K.face (rot (K := K) d)) = S.value (K.face d) := by
  have ht := (sum_eq_zero ..).mp (by simpa only [ite_eq_right h] using (S.crosses d).symm)
  simpa only [rot, Function.comp_apply, K.face_next] using ht.symm

theorem keeps_of_off_fence (d : D) (hv : S.keepsVertex (K.tail d))
    (hn : K.tail d ∉ Set.range (K.tail ∘ C.dart)) : S.keeps d := by
  obtain ⟨e, he, ht⟩ := hv
  have htake : S.takes (K.face e) := he.resolve_right fun ⟨i, he⟩ =>
    hn ⟨i, (congrArg K.tail he).trans ht⟩
  obtain ⟨j, hj⟩ := K.vertex_orbit e d ht
  change ((rot (K := K))^[j]) e = d at hj
  refine Or.inl (hj ▸ ?_)
  clear hj
  induction j with
  | zero => exact htake
  | succ j ih =>
    rw [Function.iterate_succ_apply', takes, S.value_rot_of_off _]
    · exact ih
    · intro hs
      exact hn (((iterate_rot_tail e j).trans ht) ▸ C.onSeam_tail_mem hs)

private theorem iterate_subtype_of_first_hits {α : Type*} (r : α → α) {p : α → Prop}
    (g : Subtype p → Subtype p)
    (hg : ∀ x, ∃ m > 0, (r^[m]) x.val = (g x).val ∧
      ∀ j, 0 < j → j < m → ¬ p ((r^[j]) x.val))
    (x y : Subtype p) (l : ℕ) (hl : (r^[l]) x.val = y.val) :
    ∃ j : ℕ, (g^[j]) x = y := by
  induction l using Nat.strong_induction_on generalizing x with
  | ind l ih =>
    by_cases hzero : l = 0
    · exact ⟨0, Subtype.ext (by simpa [hzero] using hl)⟩
    obtain ⟨m, hm, hxy, hfirst⟩ := hg x
    have hle : m ≤ l := by
      by_contra! h
      exact hfirst l (Nat.pos_of_ne_zero hzero) h (hl ▸ y.property)
    have hr : (r^[l - m]) (g x).val = y.val := by
      rw [← hxy, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hl]
    obtain ⟨j, hj⟩ := ih (l - m) (by omega) (g x) hr
    exact ⟨j + 1, (Function.iterate_succ_apply g j x).trans hj⟩

theorem rot_first_hit (d : S.Darts) :
    ∃ m > 0, ((rot (K := K))^[m]) d.val = (S.next (S.reverse d)).val ∧
      ∀ j, 0 < j → j < m → ¬ S.keeps (((rot (K := K))^[j]) d.val) := by
  by_cases h : S.takes (K.face (K.reverse d.val))
  · refine ⟨1, by decide, ?_, fun j hj hj' => by omega⟩
    exact (S.next_bounded (S.reverse d) h).symm
  · obtain ⟨i, hi⟩ := (S.reverse d).property.resolve_left h
    change C.dart i = K.reverse d.val at hi
    have hd : d.val = K.reverse (C.dart i) := by
      rw [hi, K.reverse_involutive]
    let a := C.dart (finRotate k i)
    let b := d.val
    have hba : K.tail b = K.tail a := by
      change K.tail d.val = K.tail (C.dart (finRotate k i))
      rw [hd, C.joins]
    obtain ⟨j, hj⟩ := K.vertex_orbit (rot (K := K) b) a ((rot_tail b).trans hba)
    obtain ⟨m, hm, hav⟩ := iterate_avoiding_both (rot (K := K)) b a ⟨j, hj⟩
    have hzero : S.value (K.face (rot (K := K) b)) = 0 := by
      change S.value (K.face (K.next (K.reverse d.val))) = 0
      rw [K.face_next, ← hi, S.forward]
    have hoff (l : ℕ) (hl : l < m) : ¬ C.OnSeam (((rot (K := K))^[l]) (rot (K := K) b)) := by
      have ht : K.tail (((rot (K := K))^[l]) (rot (K := K) b)) = K.tail a :=
        (iterate_rot_tail _ _).trans ((rot_tail _).trans hba)
      intro hs
      rcases (C.onSeam_tail_iff ht).mp hs with he | he
      · exact (hav l hl).2 he
      · apply (hav l hl).1
        exact (he.trans (congrArg (K.reverse ∘ C.dart) ((finRotate k).symm_apply_apply i))).trans hd.symm
    have hside (l : ℕ) (hl : l ≤ m) : S.value (K.face (((rot (K := K))^[l]) (rot (K := K) b))) = 0 := by
      induction l with
      | zero => exact hzero
      | succ l ih =>
        rw [Function.iterate_succ_apply', S.value_rot_of_off _ (hoff l (by omega)), ih (by omega)]
    refine ⟨m + 1, Nat.succ_pos _, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hm,
        show S.reverse d = S.fenceDart i from Subtype.ext hi.symm, S.next_fence]
      rfl
    · intro j hj hj'
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [Function.iterate_succ_apply]
      rintro (ht | hf)
      · have hz := hside l (by omega)
        exact zero_ne_one (hz.symm.trans ht)
      · exact hoff l (by omega) (Or.inl hf)

theorem vertex_orbit (d e : S.Darts) (h : S.tail d = S.tail e) :
    ∃ j : ℕ, ((S.next ∘ S.reverse)^[j]) d = e := by
  obtain ⟨j, hj⟩ := K.vertex_orbit d.val e.val (congrArg Subtype.val h)
  exact iterate_subtype_of_first_hits (rot (K := K)) (S.next ∘ S.reverse) S.rot_first_hit d e j hj

def Adj (x y : S.Verts) : Prop :=
  ∃ d, S.tail d = x ∧ S.tail (S.reverse d) = y

private theorem adj_symm {x y : S.Verts} : S.Adj x y → S.Adj y x := by
  rintro ⟨d, h, h'⟩
  exact ⟨S.reverse d, h', by simpa only [reverse] using
    (congrArg S.tail (Subtype.ext (K.reverse_involutive d.val))).trans h⟩

private theorem connected_fence (i j : Fin k) :
    Relation.ReflTransGen S.Adj (S.tail (S.fenceDart i)) (S.tail (S.fenceDart j)) := by
  have localStep (u : Fin k) : S.Adj (S.tail (S.fenceDart u))
      (S.tail (S.fenceDart (finRotate k u))) :=
    ⟨S.fenceDart u, rfl, Subtype.ext (C.joins u)⟩
  let : NeZero k := ⟨i.pos.ne'⟩
  have he : (finRotate k)^[((j - i).val)] i = j := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm i, sub_add_cancel]
  conv_rhs => rw [← he]
  induction (j - i).val with
  | zero => exact Relation.ReflTransGen.refl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (localStep _)

theorem connected (hk : 0 < k) (x y : S.Verts) : Relation.ReflTransGen S.Adj x y := by
  let root : Fin k := ⟨0, hk⟩
  let ref := S.tail (S.fenceDart root)
  have reachAux {u : V}
      (walk : Relation.ReflTransGen (fun u w => ∃ d, K.tail d = u ∧ K.tail (K.reverse d) = w)
        u ref.val) (z : S.Verts) (hz : z.val = u) : Relation.ReflTransGen S.Adj z ref := by
    induction walk using Relation.ReflTransGen.head_induction_on generalizing z with
    | refl =>
      exact (Subtype.ext hz : z = ref) ▸ Relation.ReflTransGen.refl
    | @head u w huv _ ih =>
      by_cases hf : u ∈ Set.range (K.tail ∘ C.dart)
      · obtain ⟨i, hi⟩ := hf
        have he : z = S.tail (S.fenceDart i) := Subtype.ext (hz.trans hi.symm)
        exact he ▸ S.connected_fence i root
      · obtain ⟨d, hd, hh⟩ := huv
        have hd' : S.keeps d := S.keeps_of_off_fence d ((hz.trans hd.symm) ▸ z.property)
          (hd.symm ▸ hf)
        let e : S.Darts := ⟨d, hd'⟩
        have hz' : S.tail e = z := Subtype.ext (hd.trans hz.symm)
        exact (ih (S.tail (S.reverse e)) hh).head ⟨e, hz', rfl⟩
  have reach (z : S.Verts) := reachAux (K.connected z.val ref.val) z rfl
  exact (reach x).trans (Relation.ReflTransGen.mono (fun _ _ h => S.adj_symm h) _ _ (Relation.ReflTransGen.swap _ _ (reach y)))

def reversed : Side C.reversed where
  value f := S.value f + 1
  crosses d := by
    rw [if_congr (C.onSeam_reversed d) rfl rfl, S.crosses,
      add_add_add_comm, two_eq_zero, add_zero]
  forward i := by
    have h := S.takes_backward i.rev
    change S.value (K.face (K.reverse (C.dart i.rev))) = 1 at h
    change S.value (K.face (K.reverse (C.dart i.rev))) + 1 = 0
    rw [h, two_eq_zero]

theorem reversed_takes (f : Option F) : S.reversed.takes f ↔ ¬ S.takes f := by
  change S.value f + 1 = 1 ↔ S.value f ≠ 1
  exact (by decide : ∀ a : ZMod 2, a + 1 = 1 ↔ a ≠ 1) _

theorem keeps_or_reversed (d : D) : S.keeps d ∨ S.reversed.keeps d := by
  by_cases h : S.takes (K.face d)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl ((S.reversed_takes _).mpr h))

theorem keeps_both_iff (d : D) : (S.keeps d ∧ S.reversed.keeps d) ↔ C.OnSeam d := by
  constructor
  · rintro ⟨h, h'⟩
    rcases h with h | h
    · rcases h' with h' | h'
      · exact False.elim (((S.reversed_takes _).mp h') h)
      · exact Or.inr (by rwa [C.range_reversed] at h')
    · exact Or.inl h
  · rintro (⟨i, rfl⟩ | ⟨i, hi⟩)
    · exact ⟨Or.inr ⟨i, rfl⟩, Or.inl ((S.reversed_takes _).mpr (S.not_takes_forward i))⟩
    · have he : d = K.reverse (C.dart i) := by rw [hi, K.reverse_involutive]
      exact ⟨Or.inl (he ▸ S.takes_backward i), Or.inr (by rw [C.range_reversed]; exact ⟨i, hi⟩)⟩

theorem keepsVertex_or_reversed (v : V) : S.keepsVertex v ∨ S.reversed.keepsVertex v := by
  obtain ⟨d, rfl⟩ := K.tail_surjective v
  exact (S.keeps_or_reversed d).imp (fun h => ⟨d, h, rfl⟩) (fun h => ⟨d, h, rfl⟩)

theorem keepsVertex_both_iff (v : V) :
    (S.keepsVertex v ∧ S.reversed.keepsVertex v) ↔ v ∈ Set.range (K.tail ∘ C.dart) := by
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, h'⟩
    by_contra hn
    have hr : S.reversed.keeps d := S.reversed.keeps_of_off_fence d h' (by
      rw [C.range_tail_reversed]
      exact hn)
    exact hn (C.onSeam_tail_mem ((S.keeps_both_iff d).mp ⟨hd, hr⟩))
  · rintro ⟨i, rfl⟩
    obtain ⟨h, h'⟩ := (S.keeps_both_iff (C.dart i)).mpr (Or.inl ⟨i, rfl⟩)
    exact ⟨⟨_, h, rfl⟩, ⟨_, h', rfl⟩⟩

private theorem card_subtypes {α : Type*} [Fintype α] (p q r : α → Prop)
    (hu : ∀ x, p x ∨ q x) (hi : ∀ x, (p x ∧ q x) ↔ r x) :
    Fintype.card (Subtype p) + Fintype.card (Subtype q) =
      Fintype.card α + Fintype.card (Subtype r) := by
  classical
  let A := Finset.univ.filter p
  let B := Finset.univ.filter q
  have hA : Fintype.card (Subtype p) = A.card := Fintype.card_subtype p
  have hB : Fintype.card (Subtype q) = B.card := Fintype.card_subtype q
  have hU : A ∪ B = Finset.univ := by ext x; simpa [A, B] using hu x
  have hI : A ∩ B = Finset.univ.filter r := by ext x; simpa [A, B] using hi x
  rw [hA, hB, ← Finset.card_union_add_card_inter, hU, hI, Finset.card_univ, Fintype.card_subtype]

theorem card_split_darts (hk : 3 ≤ k) :
    Fintype.card S.Darts + Fintype.card S.reversed.Darts = Fintype.card D + 2 * k := by
  have hcount := card_subtypes S.keeps S.reversed.keeps C.OnSeam S.keeps_or_reversed S.keeps_both_iff
  let e : Fin k ⊕ Fin k → Subtype C.OnSeam :=
    Sum.elim (fun i => ⟨C.dart i, Or.inl ⟨i, rfl⟩⟩)
      (fun i => ⟨K.reverse (C.dart i), Or.inr ⟨i, (K.reverse_involutive _).symm⟩⟩)
  have hinj : Function.Injective e := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (C.dart_injective (congrArg Subtype.val h))
    · exact (C.dart_ne_reverse hk i j (congrArg Subtype.val h)).elim
    · exact (C.dart_ne_reverse hk j i (congrArg Subtype.val h).symm).elim
    · exact congrArg Sum.inr (C.dart_injective (K.reverse.injective (congrArg Subtype.val h)))
  have hsurj : Function.Surjective e := by
    rintro ⟨d, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact ⟨Sum.inl i, Subtype.ext hi⟩
    · exact ⟨Sum.inr i, Subtype.ext ((congrArg K.reverse hi).trans (K.reverse_involutive _))⟩
  have he := Fintype.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)
  simp only [Fintype.card_sum, Fintype.card_fin] at he
  change Fintype.card (Subtype S.keeps) + Fintype.card (Subtype S.reversed.keeps) = _
  rw [hcount, ← he, two_mul]

theorem card_split_verts :
    Fintype.card S.Verts + Fintype.card S.reversed.Verts = Fintype.card V + k := by
  have hcount := card_subtypes S.keepsVertex S.reversed.keepsVertex
    (fun v => v ∈ Set.range (K.tail ∘ C.dart)) S.keepsVertex_or_reversed S.keepsVertex_both_iff
  change Fintype.card (Subtype S.keepsVertex) + Fintype.card (Subtype S.reversed.keepsVertex) = _
  rw [hcount]
  congr 1
  exact (@Fintype.card_congr _ _ (@Subtype.fintype V _ (fun _ => Classical.propDecidable _) _) _
    (Equiv.ofInjective (K.tail ∘ C.dart) C.tail_inj).symm).trans (Fintype.card_fin k)

theorem card_split_faces :
    Fintype.card S.Faces + Fintype.card S.reversed.Faces = Fintype.card F + 1 := by
  have he := Fintype.card_subtype_compl S.takes
  have he' := Fintype.card_congr (Equiv.subtypeEquivRight S.reversed_takes)
  have hb := Fintype.card_le_of_embedding (Function.Embedding.subtype S.takes)
  change Fintype.card (Subtype S.takes) + Fintype.card (Subtype S.reversed.takes) = _
  rw [he', he, Nat.add_sub_of_le hb, Fintype.card_option]

private noncomputable def rotation (hk : 0 < k) : RotationData S.Verts S.Darts (Option S.Faces) where
  tail := S.tail
  reverse := S.reverse
  reverse_involutive d := Subtype.ext (K.reverse_involutive d.val)
  reverse_ne d hd := K.endpoints_ne d.val (congrArg (K.tail ∘ Subtype.val) hd.symm)
  next := S.next
  tail_faceNext := S.facial_step
  tail_surjective := S.tail_surjective
  vertex_orbit := S.vertex_orbit
  face := S.face
  face_next := S.face_next
  face_surjective := by
    rintro (_ | f)
    · exact ⟨S.fenceDart ⟨0, hk⟩, (S.face_none_iff _).mpr ⟨_, rfl⟩⟩
    · exact S.face_surjective f
  nonemptyFaces := ⟨none⟩
  connected := S.connected hk

theorem euler (hk : 3 ≤ k) :
    2 * Fintype.card S.Verts + 2 * (Fintype.card S.Faces + 1) = Fintype.card S.Darts + 4 := by
  have hL := (S.rotation (by omega)).euler_le
  have hR := (S.reversed.rotation (by omega)).euler_le
  simp only [Fintype.card_option] at hL hR
  have hv := S.card_split_verts
  have hd := S.card_split_darts hk
  have hf := S.card_split_faces
  have he := K.euler
  omega

/-- The disk on one side of the oriented cut, embedded by subtype inclusion. -/
noncomputable def disk (hk : 3 ≤ k) : Disk S.Verts S.Darts S.Faces where
  tail := S.tail
  reverse := S.reverse
  reverse_involutive d := Subtype.ext (K.reverse_involutive d.val)
  endpoints_ne d h := K.endpoints_ne d.val (congrArg Subtype.val h)
  unique_dart := by
    intro d e h
    apply Subtype.ext
    exact K.unique_dart (congrArg (Prod.map Subtype.val Subtype.val) h)
  tail_surjective := S.tail_surjective
  next := S.next
  facial_step := S.facial_step
  vertex_orbit := S.vertex_orbit
  face := S.face
  face_next := S.face_next
  face_orbit := S.face_orbit
  face_simple := S.face_simple
  face_surjective := S.face_surjective
  outer_nonempty := ⟨S.fenceDart ⟨0, by omega⟩, (S.face_none_iff _).mpr ⟨_, rfl⟩⟩
  connected := S.connected (by omega)
  euler := S.euler hk

theorem disk_proper (hk : 3 ≤ k) (hK : K.Proper) (houter : ¬ S.takes none) :
    (S.disk hk).Proper := by
  change ∀ d e : S.Darts, S.face d ≠ none → S.face e ≠ none → S.face d ≠ S.face e → _
  intro d e hd he hne d' e' hd' he' ht ht' htwo
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hd
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp he
  have hf' := (S.face_some_iff d f).mp hf
  have hg' := (S.face_some_iff e g).mp hg
  have hn₁ : K.face d.val ≠ none := by
    rw [hf']
    exact fun h => houter (h ▸ f.property)
  have hn₂ : K.face e.val ≠ none := by
    rw [hg']
    exact fun h => houter (h ▸ g.property)
  have hn₃ : K.face d.val ≠ K.face e.val := by
    rw [hf', hg']
    exact fun h => hne (hf.trans ((congrArg some (Subtype.ext h)).trans hg.symm))
  have ht₁ : K.tail d.val = K.tail e.val := congrArg Subtype.val ht
  have ht₂ : K.tail d'.val = K.tail e'.val := congrArg Subtype.val ht'
  have ht₃ : K.tail d.val ≠ K.tail d'.val := fun h => htwo (Subtype.ext h)
  obtain ⟨x, hx, hxr, hor⟩ := hK d.val e.val hn₁ hn₂ hn₃ d'.val e'.val
    (((S.face_some_iff d' f).mp (hd'.trans hf)).trans hf'.symm)
    (((S.face_some_iff e' g).mp (he'.trans hg)).trans hg'.symm)
    ht₁ ht₂ ht₃
  let xd : S.Darts := ⟨x, Or.inl ((hx.trans hf').symm ▸ f.property)⟩
  refine ⟨xd, ((S.face_some_iff xd f).mpr (hx.trans hf')).trans hf.symm,
    ((S.face_some_iff (S.reverse xd) g).mpr (hxr.trans hg')).trans hg.symm, ?_⟩
  exact hor.imp (fun ⟨h₁, h₂⟩ => ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    (fun ⟨h₁, h₂⟩ => ⟨Subtype.ext h₁, Subtype.ext h₂⟩)

end Side

/-- An oriented simple cycle cuts a disk viewed on the sphere into two disks.
The returned side and its reversal provide the two disks, with the selected
face sets complementary and with exactly the fence vertices and darts shared. -/
theorem exists_cut (C : K.Fence k) (hk : 3 ≤ k) : Nonempty (Side C) := by
  obtain ⟨potential, hcross, hforward⟩ := C.face_potential_oriented hk
  exact ⟨⟨potential, hcross, hforward⟩⟩

end Pentagulation.LowerBridge.Disk.Fence
