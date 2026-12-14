import Pentagulation.PentagulationLowerDiskProfile
import Pentagulation.PentagulationLowerLeafArc

/-!
# Dihedral normalization of disk profiles

Reflection reverses the two rotations of a disk. Every word considered by
profile normalization can therefore be read off the original disk or its
reflection, with the same degrees, tags, and surplus.
-/

namespace Pentagulation.LowerBridge.Disk

open scoped Classical

variable {V D F : Type} [Fintype V] [Fintype D] [Fintype F] (K : Disk V D F)

private theorem orbit_symm (r : Equiv.Perm D) {d e : D}
    (h : ∃ n : ℕ, (r^[n]) d = e) : ∃ n : ℕ, (r.symm^[n]) d = e := by
  obtain ⟨n, hn⟩ := h
  have hs : r.SameCycle d e :=
    ⟨n, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hn⟩
  obtain ⟨j, hj⟩ := (Equiv.Perm.sameCycle_inv.mpr hs).exists_nat_pow_eq
  exact ⟨j, by simpa only [Equiv.Perm.coe_pow, Equiv.Perm.coe_inv] using hj⟩

private theorem reverse_symm_apply (d : D) : K.reverse.symm d = K.reverse d :=
  K.reverse.symm_apply_eq.mpr (K.reverse_involutive d).symm

private def mirrorNext : Equiv.Perm D := K.reverse.trans (K.next.symm.trans K.reverse)

private theorem mirrorNext_iterate (d : D) (n : ℕ) :
    (K.mirrorNext^[n]) d = K.reverse ((K.next.symm^[n]) (K.reverse d)) := by
  induction n with
  | zero => exact (K.reverse_involutive d).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' K.next.symm, ih]
    change K.reverse (K.next.symm (K.reverse (K.reverse _))) = _
    rw [K.reverse_involutive]

/-- Reflection reverses the order of the edges around each face and vertex. -/
def mirror : Disk V D F where
  tail := K.tail
  reverse := K.reverse
  reverse_involutive := K.reverse_involutive
  endpoints_ne := K.endpoints_ne
  unique_dart := K.unique_dart
  tail_surjective := K.tail_surjective
  next := K.mirrorNext
  facial_step d := by
    change K.tail (K.reverse (K.next.symm (K.reverse d))) = K.tail (K.reverse d)
    rw [← K.facial_step (K.next.symm (K.reverse d)), K.next.apply_symm_apply]
  vertex_orbit d e h := by
    let r := K.reverse.trans K.next
    have hr : (K.mirrorNext : D → D) ∘ K.reverse = r.symm := by
      funext a
      change K.reverse (K.next.symm (K.reverse (K.reverse a))) = K.reverse.symm (K.next.symm a)
      rw [K.reverse_involutive, K.reverse_symm_apply]
    rw [hr]
    exact orbit_symm r (K.vertex_orbit d e h)
  face := K.face ∘ K.reverse
  face_next d := by
    change K.face (K.reverse (K.reverse (K.next.symm (K.reverse d)))) = K.face (K.reverse d)
    rw [K.reverse_involutive, ← K.face_next (K.next.symm (K.reverse d)), K.next.apply_symm_apply]
  face_orbit d e h := by
    obtain ⟨n, hn⟩ := orbit_symm K.next (K.face_orbit (K.reverse d) (K.reverse e) h)
    exact ⟨n, (K.mirrorNext_iterate d n).trans (by rw [hn, K.reverse_involutive])⟩
  face_simple d e hf ht := by
    apply K.reverse.injective
    apply K.next.injective
    exact K.face_simple _ _ (by rwa [K.face_next, K.face_next])
      (by rw [K.facial_step, K.facial_step, K.reverse_involutive, K.reverse_involutive, ht])
  face_surjective f := by
    obtain ⟨d, hd⟩ := K.face_surjective f
    exact ⟨K.reverse d, by simpa only [Function.comp_apply, K.reverse_involutive d] using hd⟩
  outer_nonempty := by
    obtain ⟨d, hd⟩ := K.outer_nonempty
    exact ⟨K.reverse d, by simpa only [Function.comp_apply, K.reverse_involutive d] using hd⟩
  connected := K.connected
  euler := K.euler

theorem mirror_onBoundary (v : V) : K.mirror.OnBoundary v ↔ K.OnBoundary v := by
  constructor
  · rintro ⟨d, hd, hf⟩
    exact ⟨K.next (K.reverse d), by
      rw [K.facial_step, K.reverse_involutive]; exact hd, (K.face_next _).trans hf⟩
  · rintro ⟨d, hd, hf⟩
    refine ⟨K.reverse (K.next.symm d), ?_, ?_⟩
    · change K.tail (K.reverse (K.next.symm d)) = v
      rw [← K.facial_step, K.next.apply_symm_apply, hd]
    · change K.face (K.reverse (K.reverse (K.next.symm d))) = none
      rw [K.reverse_involutive, ← K.face_next (K.next.symm d), K.next.apply_symm_apply, hf]

theorem mirror_tagSafe (tag : V → Bool) (h : K.TagSafe tag) : K.mirror.TagSafe tag := by
  intro d hT hH
  exact (h d hT hH).elim (fun hf => Or.inr (by
    change K.face (K.reverse (K.reverse d)) = none
    rwa [K.reverse_involutive])) Or.inl

theorem mirror_proper (h : K.Proper) : K.mirror.Proper := by
  intro d e hd he hne d' e' hd' he' ht ht' hneq
  let x (a : D) := K.next (K.reverse a)
  have hf (a : D) : K.face (x a) = K.mirror.face a := K.face_next _
  have htail (a : D) : K.tail (x a) = K.mirror.tail a :=
    (K.facial_step _).trans (congrArg K.tail (K.reverse_involutive a))
  obtain ⟨a, ha, har, heither⟩ := h (x d) (x e) (by rwa [hf]) (by rwa [hf]) (by rwa [hf, hf])
    (x d') (x e') (by rwa [hf, hf]) (by rwa [hf, hf])
    (by rwa [htail, htail]) (by rwa [htail, htail]) (by rwa [htail, htail])
  refine ⟨K.reverse a, ?_, ?_, ?_⟩
  · change K.face (K.reverse (K.reverse a)) = K.mirror.face d
    rw [K.reverse_involutive, ha, hf]
  · change K.face (K.reverse (K.reverse (K.reverse a))) = K.mirror.face e
    rw [K.reverse_involutive (K.reverse a), har, hf]
  · change ((K.tail (K.reverse a) = K.mirror.tail d ∧
        K.tail (K.reverse (K.reverse a)) = K.mirror.tail d') ∨
      (K.tail (K.reverse a) = K.mirror.tail d' ∧
        K.tail (K.reverse (K.reverse a)) = K.mirror.tail d))
    rw [K.reverse_involutive]
    rw [htail, htail] at heither
    tauto

variable [DecidableEq V] [DecidableEq F]

omit [DecidableEq V] in
theorem mirror_faceDarts_card (f : Option F) :
    (K.mirror.faceDarts f).card = (K.faceDarts f).card := by
  refine Finset.card_bij' (fun d _ => K.reverse d) (fun d _ => K.reverse d) ?_ ?_
    (fun d _ => K.reverse_involutive d) (fun d _ => K.reverse_involutive d)
  · intro d hd
    exact (K.mem_faceDarts ..).mpr ((K.mirror.mem_faceDarts d f).mp hd)
  · intro d hd
    apply (K.mirror.mem_faceDarts ..).mpr
    change K.face (K.reverse (K.reverse d)) = f
    rw [K.reverse_involutive]
    exact (K.mem_faceDarts ..).mp hd

omit [DecidableEq V] in
theorem mirror_boundaryLength : K.mirror.boundaryLength = K.boundaryLength :=
  K.mirror_faceDarts_card none

omit [DecidableEq V] in
theorem mirror_surplus : K.mirror.surplus = K.surplus := by
  unfold Disk.surplus
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : K.mirror.size f = K.size f := K.mirror_faceDarts_card (some f)
  rw [he]

theorem mirror_regular (h : K.Regular) : K.mirror.Regular := by
  constructor
  · intro v hv
    exact h.1 v (fun hd => hv ((K.mirror_onBoundary v).mpr hd))
  · intro f
    have he : K.mirror.size f = K.size f := K.mirror_faceDarts_card (some f)
    rw [he]
    exact h.2 f

theorem boundaryWord_rotate (tag : V → Bool) (d : D) (hd : K.face d = none)
    (i : ℕ) (hi : i ≤ K.boundaryLength) :
    K.boundaryWord tag ((K.next^[i]) d) =
      (K.boundaryWord tag d).drop i ++ (K.boundaryWord tag d).take i := by
  let b := K.boundaryLength
  have hlen : (K.boundaryWord tag d).length = b := by simp [boundaryWord, b]
  apply List.ext_getElem
  · simp only [boundaryWord, List.length_map, List.length_range, List.length_append,
      List.length_drop, List.length_take]
    omega
  · intro j hj hj'
    have hjb : j < b := by simpa [boundaryWord, b] using hj
    by_cases hleft : j < b - i
    · rw [List.getElem_append_left (by simpa only [List.length_drop, hlen] using hleft)]
      simp only [boundaryWord, List.getElem_map, List.getElem_range, List.getElem_drop]
      rw [← Function.iterate_add_apply, add_comm j i]
    · have hr : ((K.boundaryWord tag d).drop i).length ≤ j := by
        simpa only [List.length_drop, hlen] using (Nat.le_of_not_gt hleft)
      rw [List.getElem_append_right hr]
      simp only [List.getElem_take, List.length_drop, boundaryWord, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      rw [← Function.iterate_add_apply]
      have heq : j + i = (j - (b - i)) + b := by omega
      rw [heq, Function.iterate_add_apply, K.boundary_period d hd]

theorem exists_mirrorWord_reverse (tag : V → Bool) (d : D) (hd : K.face d = none) :
    ∃ e, K.mirror.face e = none ∧ K.mirror.boundaryWord tag e = (K.boundaryWord tag d).reverse := by
  let b := K.boundaryLength
  let t := (K.next^[b - 1]) d
  let e := K.reverse (K.next.symm t)
  have htail (i : ℕ) :
      K.mirror.tail ((K.mirror.next^[i]) e) = K.tail ((K.next.symm^[i]) t) := by
    change K.tail ((K.mirrorNext^[i]) e) = _
    rw [K.mirrorNext_iterate]
    change K.tail (K.reverse ((K.next.symm^[i]) (K.reverse (K.reverse (K.next.symm t))))) = _
    rw [K.reverse_involutive, ← K.facial_step, ← Function.iterate_succ_apply K.next.symm,
      Function.iterate_succ_apply' K.next.symm, K.next.apply_symm_apply]
  have he : K.mirror.face e = none := by
    change K.face (K.reverse (K.reverse (K.next.symm t))) = none
    rw [K.reverse_involutive, ← K.face_next (K.next.symm t), K.next.apply_symm_apply]
    exact (K.face_iterate ..).trans hd
  refine ⟨e, he, ?_⟩
  apply List.ext_getElem
  · simp only [boundaryWord, List.length_map, List.length_range, List.length_reverse, K.mirror_boundaryLength]
  · intro i hi hi'
    have hib : i < b := by simpa [boundaryWord, K.mirror_boundaryLength, b] using hi
    rw [List.getElem_reverse]
    simp only [boundaryWord, List.getElem_map, List.getElem_range, List.length_map, List.length_range, htail]
    have heq : (K.next.symm^[i]) t = (K.next^[b - 1 - i]) d := by
      have hc : t = (K.next^[i]) ((K.next^[b - 1 - i]) d) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega : i ≤ b-1)]
      rw [hc]
      exact (Function.LeftInverse.iterate K.next.leftInverse_symm i) _
    rw [heq]
    rfl

private theorem foldl_choose_mem {α : Type*} (r : α → α → Bool) (x : α) (xs : List α) :
    xs.foldl (fun a b => if r a b then b else a) x = x ∨
      xs.foldl (fun a b => if r a b then b else a) x ∈ xs := by
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : r x a = true
    · rw [ite_eq_left h]
      exact (ih a).elim (fun he => Or.inr (List.mem_cons.mpr (Or.inl he)))
        (fun hj => Or.inr (List.mem_cons_of_mem _ hj))
    · rw [ite_eq_right h]
      exact (ih x).imp_right (List.mem_cons_of_mem _)

private theorem profile_eq {p q : LowerProfiles.Profile} (hr : p.rim = q.rim)
    (hs : p.surplus = q.surplus) : p = q := by
  cases p
  cases q
  simp_all

/-- Peeling soundness on disk words supplies acceptance of their normalized
profiles, including when normalization chooses the reversed orientation. -/
theorem search_normalize_of_peelingSound (sound : PeelingSound)
    (tag : V → Bool) (d : D) (hd : K.face d = none)
    (hreg : K.Regular) (hproper : K.Proper) (hTag : K.TagSafe tag)
    (depth : ℕ) (hdepth : Fintype.card V < depth) :
    LowerProfiles.search depth
      (⟨K.boundaryWord tag d, K.surplus⟩ : LowerProfiles.Profile).normalize = true := by
  let w := K.boundaryWord tag d
  let rotations (x : List ℕ) := (List.range x.length).map fun i => x.drop i ++ x.take i
  let words := rotations w ++ rotations w.reverse
  let q := (⟨w, K.surplus⟩ : LowerProfiles.Profile).normalize
  have hs : q.surplus = K.surplus := rfl
  rcases foldl_choose_mem (fun a b : List ℕ => compare b a == .lt) w words with he | hm
  · have hq : q = ⟨w, K.surplus⟩ := profile_eq he hs
    change LowerProfiles.search depth q = true
    rw [hq]
    exact sound V D F K tag hreg hproper hTag d hd depth hdepth
  change q.rim ∈ rotations w ++ rotations w.reverse at hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨i, hi, hw⟩ := List.mem_map.mp h
    have hlen : w.length = K.boundaryLength := by simp [w, boundaryWord]
    have hi' : i ≤ K.boundaryLength := Nat.le_of_lt ((hlen ▸ List.mem_range.mp hi))
    have hq : q = ⟨K.boundaryWord tag ((K.next^[i]) d), K.surplus⟩ :=
      profile_eq (hw.symm.trans (K.boundaryWord_rotate tag d hd i hi').symm) hs
    change LowerProfiles.search depth q = true
    rw [hq]
    exact sound V D F K tag hreg hproper hTag _ ((K.face_iterate ..).trans hd) depth hdepth
  · obtain ⟨e, he, hword⟩ := K.exists_mirrorWord_reverse tag d hd
    obtain ⟨i, hi, hw⟩ := List.mem_map.mp h
    have hlen : w.reverse.length = K.mirror.boundaryLength := by
      simp [w, boundaryWord, K.mirror_boundaryLength]
    have hi' : i ≤ K.mirror.boundaryLength := Nat.le_of_lt ((hlen ▸ List.mem_range.mp hi))
    have hq : q = ⟨K.mirror.boundaryWord tag ((K.mirror.next^[i]) e), K.mirror.surplus⟩ := by
      apply profile_eq _ (hs.trans K.mirror_surplus.symm)
      rw [K.mirror.boundaryWord_rotate tag e he i hi', hword]
      exact hw.symm
    change LowerProfiles.search depth q = true
    rw [hq]
    exact sound V D F K.mirror tag (K.mirror_regular hreg) (K.mirror_proper hproper)
      (K.mirror_tagSafe tag hTag) _ ((K.mirror.face_iterate ..).trans he) depth hdepth

end Pentagulation.LowerBridge.Disk
