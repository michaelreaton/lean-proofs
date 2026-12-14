import Pentagulation.PentagulationSixCoverFinish

/-!
# Audit the exact count using only the original sphere maps

The statement quantifies over the vertex count explicitly. It uses
the graph condition from the original problem, and spells out both
allowed conjugacies of the permutations on darts.
-/

namespace Pentagulation.Six

theorem audit_count (n : ℕ) (hn : 19 ≤ n) :
    ∃ (v : Fin 6 → ℕ) (M : ∀ i, SphereMap n (n + 14) (v i)),
      (∀ i, ThreeConnected (M i).graph) ∧
      (∀ i j, (∃ f : Dart n (n + 14) ≃ Dart n (n + 14),
        (∀ d, f ((M i).reverse d) = (M j).reverse (f d)) ∧
        ((∀ d, f (faceNext n (n + 14) ((M i).reverse d)) =
          faceNext n (n + 14) ((M j).reverse (f d))) ∨
         (∀ d, f (faceNext n (n + 14) ((M i).reverse d)) =
          ((M j).reverse.trans (faceNext n (n + 14))).symm (f d)))) → i = j) ∧
      ∀ (w : ℕ) (A : SphereMap n (n + 14) w), ThreeConnected A.graph →
        ∃ (i : Fin 6) (f : Dart n (n + 14) ≃ Dart n (n + 14)),
          (∀ d, f (A.reverse d) = (M i).reverse (f d)) ∧
          ((∀ d, f (faceNext n (n + 14) (A.reverse d)) =
            faceNext n (n + 14) ((M i).reverse (f d))) ∨
           (∀ d, f (faceNext n (n + 14) (A.reverse d)) =
            ((M i).reverse.trans (faceNext n (n + 14))).symm (f d))) := by
  obtain ⟨rep,distinct,all⟩ := six_theorem n hn
  refine ⟨fun i => (rep i).v,fun i => (rep i).map,fun i => (rep i).threeConnected,?_,?_⟩
  · rintro i j ⟨f,hr,ho⟩
    exact distinct i j ⟨⟨f,hr,ho⟩⟩
  · intro w A h
    obtain ⟨i,⟨f⟩⟩ := all ⟨w,A,h⟩
    exact ⟨i,f.dart,f.reverse_comm,f.rotation_comm⟩

#print axioms cover
#print axioms six_theorem
#print axioms audit_count

end Pentagulation.Six
