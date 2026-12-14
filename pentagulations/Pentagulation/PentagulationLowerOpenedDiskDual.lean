import Pentagulation.PentagulationLowerCutRotation
import Pentagulation.PentagulationLowerOpenedGraph

/-!
# The dual rotation system of a pentagulation

Primal faces become dual vertices. The primal vertex rotation becomes the
dual face permutation, and a designated primal vertex names the outer face.
-/

namespace Pentagulation.SphereMap

open LowerBridge

variable {n p v : ℕ} (M : SphereMap n p v)

private theorem rotate_reaches {m : ℕ} (i j : Fin m) :
    ∃ l : ℕ, (finRotate m)^[l] i = j := by
  let : NeZero m := ⟨i.pos.ne'⟩
  exact ⟨(j - i).val, by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm i, sub_add_cancel]⟩

theorem faceNext_orbit_of_face_eq (d e : Dart n p) (h : dartFace d = dartFace e) :
    ∃ l : ℕ, (faceNext n p)^[l] d = e := by
  have hmarked (l : ℕ) (i : Fin n) :
      ((faceNext n p)^[l]) (Sum.inl i) = Sum.inl ((finRotate n)^[l] i) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have hpent (l : ℕ) (f : Fin p) (i : Fin 5) :
      ((faceNext n p)^[l]) (Sum.inr (f, i)) = Sum.inr (f, (finRotate 5)^[l] i) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  rcases d with i | ⟨f, i⟩ <;> rcases e with j | ⟨g, j⟩
  · obtain ⟨l, hl⟩ := rotate_reaches i j
    exact ⟨l, by rw [hmarked, hl]⟩
  · simp [dartFace] at h
  · simp [dartFace] at h
  · have he : f = g := Option.some.inj h
    subst g
    obtain ⟨l, hl⟩ := rotate_reaches i j
    exact ⟨l, by rw [hpent, hl]⟩

private theorem dartFace_surj (hn : 0 < n) : Function.Surjective (dartFace (n := n) (p := p)) := by
  rintro (_ | f)
  · exact ⟨Sum.inl ⟨0, hn⟩, rfl⟩
  · exact ⟨Sum.inr (f, 0), rfl⟩

def primalRotation (hc : ThreeConnected M.graph) (hn : 0 < n) :
    RotationData (Fin v) (Dart n p) (Option (Fin p)) where
  tail := M.tail
  reverse := M.reverse
  reverse_involutive := M.reverse_involutive
  reverse_ne := M.reverse_ne
  next := faceNext n p
  tail_faceNext := M.tail_faceNext
  tail_surjective := M.tail_surjective
  vertex_orbit := M.vertex_orbit
  face := dartFace
  face_next := dartFace_faceNext
  face_surjective := dartFace_surj hn
  nonemptyFaces := ⟨none⟩
  connected u w := (M.graph.reachable_iff_reflTransGen u w).mp ((M.graph_connected hc).preconnected u w)

private def markFace (outer u : Fin v) : Option {x : Fin v // x ≠ outer} :=
  if h : u = outer then none else some ⟨u, h⟩

private theorem markFace_injective (outer : Fin v) : Function.Injective (markFace outer) := by
  intro x y h
  by_cases hx : x = outer <;> by_cases hy : y = outer
  · exact hx.trans hy.symm
  · simp [markFace, hx, hy] at h
  · simp [markFace, hx, hy] at h
  · simpa [markFace, hx, hy, Subtype.ext_iff] using h

/-- The dual sphere viewed as a disk, with any dual face designated outer. -/
def dualDisk (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (outer : Fin v) :
    Disk (Option (Fin p)) (Dart n p) {x : Fin v // x ≠ outer} where
  tail := dartFace
  reverse := M.reverse
  reverse_involutive := M.reverse_involutive
  endpoints_ne d := (M.dartFace_reverse_ne hn d).symm
  unique_dart := M.dual_dart_injective hc hn
  tail_surjective := dartFace_surj (by omega)
  next := M.reverse.trans (faceNext n p)
  facial_step d := dartFace_faceNext _
  vertex_orbit d e h := by
    have he : (M.reverse.trans (faceNext n p) : Dart n p → Dart n p) ∘ M.reverse = faceNext n p := by
      funext a
      exact congrArg (faceNext n p) (M.reverse_involutive a)
    rw [he]
    exact faceNext_orbit_of_face_eq d e h
  face := markFace outer ∘ M.tail
  face_next d := congrArg (markFace outer) (M.tail_rot d)
  face_orbit d e h := M.vertex_orbit d e (markFace_injective _ h)
  face_simple d e h he := M.eq_of_face_tail he (markFace_injective _ h)
  face_surjective f := by
    obtain ⟨d, hd⟩ := M.tail_surjective f.val
    refine ⟨d, ?_⟩
    change markFace outer (M.tail d) = some f
    rw [hd]
    simp [markFace, f.property]
  outer_nonempty := by
    obtain ⟨d, hd⟩ := M.tail_surjective outer
    exact ⟨d, by simp [Function.comp_apply, hd, markFace]⟩
  connected := (M.primalRotation hc (by omega)).face_connected
  euler := by
    have hf : Fintype.card {u : Fin v // u ≠ outer} = v - 1 := by
      simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
        Fintype.card_subtype_compl (fun u : Fin v => u = outer)
    simp only [Fintype.card_option, Fintype.card_fin, card_dart, hf]
    have he := M.euler
    have hv := outer.isLt
    omega

@[simp] theorem dualDisk_face_none_iff (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (outer : Fin v) (d : Dart n p) :
    (M.dualDisk hc hn outer).face d = none ↔ M.tail d = outer := by
  change markFace outer (M.tail d) = none ↔ _
  by_cases he : M.tail d = outer <;> simp [markFace, he]

theorem dualDisk_face_some_iff (hc : ThreeConnected M.graph) (hn : 3 ≤ n)
    (outer : Fin v) (d : Dart n p) (f : {x : Fin v // x ≠ outer}) :
    (M.dualDisk hc hn outer).face d = some f ↔ M.tail d = f.val := by
  change markFace outer (M.tail d) = some f ↔ _
  by_cases he : M.tail d = outer
  · simp [he, markFace, Ne.symm f.property]
  · simp [markFace, he, Subtype.ext_iff]

/-- The faces of the dual meet properly. The shared dual edge is forced by
the two opposite occurrences of a primal edge. -/
theorem dualDisk_proper (hc : ThreeConnected M.graph) (hn : 3 ≤ n) (outer : Fin v) :
    (M.dualDisk hc hn outer).Proper := by
  intro a b _ _ hab a' b' ha hb hu hw huw
  change dartFace a = dartFace b at hu
  change dartFace a' = dartFace b' at hw
  have haa : M.tail a' = M.tail a := markFace_injective _ ha
  have hbb : M.tail b' = M.tail b := markFace_injective _ hb
  have hneq : M.tail a ≠ M.tail b := fun he => hab (congrArg (markFace outer) he)
  have hfa : dartFace a ≠ dartFace a' := huw
  have haedge : faceNext n p a = b ∨ faceNext n p b = a :=
    M.consecutive_of_shared hc (by omega) hu hw hfa (fun h => hneq (congrArg M.tail h))
      haa.symm hbb.symm
  have hbedge : faceNext n p a' = b' ∨ faceNext n p b' = a' :=
    M.consecutive_of_shared hc (by omega) hw hu hfa.symm
      (fun h => hneq (haa.symm.trans ((congrArg M.tail h).trans hbb))) haa hbb
  have sameDir {x y : Dart n p} (h₁ : M.tail x = M.tail y)
      (h₂ : M.tail (faceNext n p x) = M.tail (faceNext n p y)) : x = y :=
    M.unique_dart (Prod.ext h₁ ((M.tail_faceNext x).symm.trans (h₂.trans (M.tail_faceNext y))))
  have oppose {x y : Dart n p} (h₁ : M.tail x = M.tail (faceNext n p y))
      (h₂ : M.tail (faceNext n p x) = M.tail y) : M.reverse x = y := by
    apply M.unique_dart
    exact Prod.ext ((M.tail_faceNext x).symm.trans h₂)
      ((congrArg M.tail (M.reverse_reverse x)).trans (h₁.trans (M.tail_faceNext y)))
  rcases haedge with haedge | haedge <;> rcases hbedge with hbedge | hbedge
  · have he : a = a' := sameDir haa.symm (by rw [haedge, hbedge, hbb])
    exact (hfa (congrArg dartFace he)).elim
  · have hrev : M.reverse a = b' := oppose (by rw [hbedge, haa]) (by rw [haedge, hbb])
    refine ⟨a, rfl, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · change markFace outer (M.tail (M.reverse a)) = markFace outer (M.tail b)
      rw [hrev, hbb]
    · exact (congrArg dartFace hrev).trans hw.symm
  · have hrev : M.reverse b = a' := oppose (by rw [hbedge, hbb]) (by rw [haedge, haa])
    have hrev' : M.reverse a' = b := by rw [← hrev, M.reverse_reverse]
    refine ⟨a', ha, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · change (M.dualDisk hc hn outer).face (M.reverse a') = (M.dualDisk hc hn outer).face b
      rw [hrev']
    · exact (congrArg dartFace hrev').trans hu.symm
  · have he : b' = b := sameDir hbb (by rw [haedge, hbedge, haa])
    exact (hfa (hu.trans ((congrArg dartFace he.symm).trans hw.symm))).elim

end Pentagulation.SphereMap
