import Pentagulation.PentagulationSixCoverOutside
import Pentagulation.PentagulationSixCoverPotential

/-!
# The long face is intrinsic to the graph

A target pentagon cannot be contained in the image of the induced
marked cycle, since it is shorter. Thus every target pentagon gets
the common color of the vertices away from that cycle. Every edge
across which the color changes must belong to the long face.
-/
namespace Pentagulation.Six.Graph
open SphereMap
open scoped Classical

variable {n p v w : ℕ} {M : SphereMap n p v} {N : SphereMap n p w}

theorem no_five (hn : 5 < n) (a : Fin 5 → Fin n) (inj : Function.Injective a)
    (h : ∀ i, finRotate n (a i) = a (finRotate 5 i) ∨ finRotate n (a (finRotate 5 i)) = a i) :
    False := by
  have next (i) : ∃ j, a j = finRotate n (a i) := by
    rcases h i with he|he
    · exact ⟨_,he.symm⟩
    have hp := h ((finRotate 5).symm i)
    rw [Equiv.apply_symm_apply] at hp
    rcases hp with hp|hp
    · exact ((by decide : ∀ i, (finRotate 5).symm i ≠ finRotate 5 i) i
        (inj ((finRotate n).injective (hp.trans he.symm)))).elim
    · exact ⟨_,hp.symm⟩
  have all (k : ℕ) : ∃ j, a j = ((finRotate n)^[k]) (a 0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨j,hj⟩ := ih
      rw [Function.iterate_succ_apply',← hj]
      exact next j
  have surj : Function.Surjective a := by
    intro x
    let : NeZero n := ⟨by omega⟩
    have := all (x - a 0).val
    rwa [← finCycle_eq_finRotate_iterate,finCycle_apply,add_comm (a 0),sub_add_cancel] at this
  have := Fintype.card_le_of_surjective a surj
  simp at this
  omega

theorem meets (hc : ThreeConnected M.graph) (hn : 5 < n) (g : M.graph ≃g N.graph)
    (j : Fin p) : ∃ i, ¬M.OnMarked (g.symm (N.tail (.inr (j,i)))) := by
  by_contra! h
  unfold OnMarked at h
  choose a ha using h
  apply no_five hn a
  · exact fun i k he => N.pentagons_simple j (g.symm.injective
      ((ha i).trans ((congrArg (fun t => M.tail (.inl t)) he).trans (ha k).symm)))
  intro i
  apply (M.boundary_adj_iff hc (by omega) _ _).mp
  rw [← ha,← ha]
  exact g.symm.map_rel_iff.mpr ⟨.inr (j,i),rfl,(N.facial_step _).symm⟩

theorem incident {d : Dart n p} (h : dartFace d = none) :
    M.OnMarked (M.tail d) ∧ M.OnMarked (M.tail (M.reverse d)) := by
  rcases d with i | ⟨j,i⟩
  · exact ⟨⟨i,rfl⟩,⟨finRotate n i,(M.facial_step _).symm⟩⟩
  · contradiction

theorem zero_off (d : Dart n p) (h : ¬M.OnMarked (M.tail d)) :
    mark d + mark (M.reverse d) = 0 := by
  have hd : dartFace d ≠ none := fun he => h (incident (M := M) he).1
  have hr : dartFace (M.reverse d) ≠ none := fun he =>
    h (by simpa [M.reverse_reverse] using (incident (M := M) he).2)
  simp [mark,hd,hr]

theorem pentagon_color (hc : ThreeConnected M.graph) (hn : 5 < n)
    (g : M.graph ≃g N.graph) (f : Equiv.Perm (Dart n p))
    (ht : ∀ d, N.tail (f d) = g (M.tail d))
    (hr : ∀ d, f (M.reverse d) = N.reverse (f d))
    (side : Option (Fin p) → ZMod 2)
    (hs : ∀ d, mark d + mark (M.reverse d) =
      side (dartFace (f d)) + side (dartFace (N.reverse (f d)))) :
    ∃ c, ∀ j, side (some j) = c := by
  let y (d : Dart n p) := side (dartFace d)
  have across' (d : Dart n p) (h : ¬ M.OnMarked (g.symm (N.tail d))) :
      y (N.reverse d) = y d := by
    obtain ⟨x,rfl⟩ := f.surjective d
    rw [ht,g.symm_apply_apply] at h
    have he : y (f x) + y (N.reverse (f x)) = 0 := (hs x).symm.trans (zero_off x h)
    exact add_left_cancel (he.trans (two_eq_zero _).symm)
  let pick := Function.surjInv N.tail_surjective
  have hp (x) : N.tail (pick x) = x := Function.surjInv_eq N.tail_surjective x
  let color (u) := y (pick (g u))
  have at_vertex (d) (u) (he : N.tail d = g u) (hu : ¬M.OnMarked u) :
      y d = color u := by
    refine N.eq_of_rot_invariant_at y (g u) ?_ he (he.trans (hp _).symm)
    intro e he'
    have h : ¬M.OnMarked (g.symm (N.tail e)) := by rwa [he',g.symm_apply_apply]
    simpa only [y,dartFace_faceNext] using across' e h
  have hlocal (u w) (h : M.graph.Adj u w) (hu : ¬ M.OnMarked u) (hw : ¬ M.OnMarked w) :
      color u = color w := by
    obtain ⟨d,rfl,rfl⟩ := h
    rw [← at_vertex _ _ (ht d) hu,← at_vertex _ _ (ht (M.reverse d)) hw,hr]
    exact (across' (f d) (by rwa [ht,g.symm_apply_apply])).symm
  obtain ⟨c,hc'⟩ := unmarked_constant hc (by omega) color hlocal
  refine ⟨c,fun j => ?_⟩
  obtain ⟨i,hi⟩ := meets hc hn g j
  exact (at_vertex (.inr (j,i)) _ (g.apply_symm_apply _).symm hi).trans (hc' _ hi)

theorem preserves (hc : ThreeConnected M.graph) (hc' : ThreeConnected N.graph)
    (hn : 5 < n) (g : M.graph ≃g N.graph) (x : Fin v) (hx : OnBoundary M x) :
    OnBoundary N (g x) := by
  obtain ⟨f,ht,hr⟩ := dart_equiv g
  obtain ⟨side,hs⟩ := potential (by omega) hc' g f ht hr
  obtain ⟨c,hc₀⟩ := pentagon_color hc hn g f ht hr side hs
  obtain ⟨i,rfl⟩ := hx
  let d : Dart n p := .inl i
  have h : mark d + mark (M.reverse d) = 1 := by
    have hne : dartFace (M.reverse d) ≠ none := M.dartFace_reverse_ne (by omega) d
    simp [mark,hne,show dartFace d = none from rfl]
  rw [hs] at h
  change OnBoundary N (g (M.tail d))
  rw [← ht]
  cases he : dartFace (f d) with
  | none =>
    obtain ⟨j,hj⟩ := (incident (M := N) he).1
    exact ⟨j,hj.symm⟩
  | some j =>
    cases ha : dartFace (N.reverse (f d)) with
    | none =>
      obtain ⟨k,hk⟩ := (incident (M := N) ha).2
      rw [N.reverse_reverse] at hk
      exact ⟨k,hk.symm⟩
    | some k =>
      rw [he,ha,hc₀,hc₀,two_eq_zero] at h
      exact (zero_ne_one h).elim

end Pentagulation.Six.Graph
