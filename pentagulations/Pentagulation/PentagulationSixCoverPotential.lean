import Pentagulation.PentagulationSixCoverAudit

/-!
# Transporting the marked cycle through a graph isomorphism

Its edge indicator still has even degree at every vertex, so the
sphere rotation of the target supplies a face potential. It changes
precisely across the edges of the transported cycle.
-/
namespace Pentagulation.Six.Graph
open SphereMap
open scoped Classical
open Finset

variable {n p v w : ℕ} {M : SphereMap n p v} {N : SphereMap n p w}

theorem dart_equiv (g : M.graph ≃g N.graph) :
    ∃ f : Equiv.Perm (Dart n p), (∀ d, N.tail (f d) = g (M.tail d)) ∧
      ∀ d, f (M.reverse d) = N.reverse (f d) := by
  have edge (d) : N.graph.Adj (g (M.tail d)) (g (M.tail (M.reverse d))) :=
    g.map_rel_iff.mpr ⟨d,rfl,rfl⟩
  change ∀ d, ∃ a, N.tail a = _ ∧ N.tail (N.reverse a) = _ at edge
  choose f ht hh using edge
  have hi : Function.Injective f := by
    intro d e h
    exact M.unique_dart (Prod.ext
      (g.injective ((ht d).symm.trans ((congrArg N.tail h).trans (ht e))))
      (g.injective ((hh d).symm.trans ((congrArg (N.tail ∘ N.reverse) h).trans (hh e)))))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),ht,?_⟩
  intro d
  apply N.unique_dart
  apply Prod.ext
  · exact (ht _).trans (hh _).symm
  · change N.tail (N.reverse (f _)) = N.tail (N.reverse (N.reverse (f d)))
    rw [hh,M.reverse_involutive,N.reverse_involutive,ht]

def mark (d : Dart n p) : ZMod 2 := if dartFace d = none then 1 else 0

theorem even_mark (M : SphereMap n p v) (P : Fin v → Prop) [DecidablePred P] :
    (∑ d, if P (M.tail d) then mark d + mark (M.reverse d) else 0) = 0 := by
  have eq : (∑ d, if P (M.tail d) then mark (M.reverse d) else 0) =
      ∑ d, if P (M.tail d) then mark d else 0 := by
    rw [← Equiv.sum_comp M.reverse (fun d => if P (M.tail d) then mark (M.reverse d) else 0),
      ← Equiv.sum_comp (faceNext n p) (fun d => if P (M.tail d) then mark d else 0)]
    simp [mark,M.reverse_reverse,M.facial_step]
  calc
    _ = (∑ d, if P (M.tail d) then mark d else 0) +
        ∑ d, if P (M.tail d) then mark (M.reverse d) else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d _ => by split <;> simp
    _ = 0 := by rw [eq,two_eq_zero]

theorem potential (hn : 3 ≤ n) (hc : ThreeConnected N.graph)
    (g : M.graph ≃g N.graph) (f : Equiv.Perm (Dart n p))
    (ht : ∀ d, N.tail (f d) = g (M.tail d))
    (hr : ∀ d, f (M.reverse d) = N.reverse (f d)) :
    ∃ side : Option (Fin p) → ZMod 2, ∀ d,
      mark d + mark (M.reverse d) = side (dartFace (f d)) + side (dartFace (N.reverse (f d))) := by
  let a := N.primalRotation hc (by omega)
  let y (d) := mark (f.symm d) + mark (M.reverse (f.symm d))
  have he : 2 * Fintype.card (Fin w) + 2 * Fintype.card (Option (Fin p)) =
      Fintype.card (Dart n p) + 4 := by
    simpa only [Fintype.card_option,Fintype.card_fin,card_dart] using N.euler
  have rev (d) : y (N.reverse d) = y d := by
    obtain ⟨x,rfl⟩ := f.surjective d
    simp only [y,← hr,Equiv.symm_apply_apply,M.reverse_reverse,add_comm]
  have div (u) : (∑ d, if N.tail d = u then y d else 0) = 0 := by
    rw [← Equiv.sum_comp f (fun d => if N.tail d = u then y d else 0)]
    simp only [ht,y,Equiv.symm_apply_apply]
    exact even_mark M (fun x => g x = u)
  obtain ⟨side,hs⟩ := a.face_potential he faceNext_orbit_of_face_eq y rev div
  exact ⟨side,fun d => by simpa only [y,Equiv.symm_apply_apply] using! hs (f d)⟩

end Pentagulation.Six.Graph
