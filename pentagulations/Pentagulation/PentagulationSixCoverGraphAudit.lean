import Pentagulation.PentagulationSixCoverGraphs

/-!
# Audit the count up to graph isomorphism alone

Every three-connected sphere map of the specified size has underlying
graph isomorphic to exactly one of the six graphs. Only the forward
implication from map isomorphism to graph isomorphism is needed.
-/
namespace Pentagulation.Six

theorem audit_graph_count (n : ℕ) (hn : 19 ≤ n) :
    ∃ (v : Fin 6 → ℕ) (M : ∀ i, SphereMap n (n + 14) (v i)),
      (∀ i, ThreeConnected (M i).graph) ∧
      (∀ i j, Nonempty ((M i).graph ≃g (M j).graph) → i = j) ∧
      ∀ (w : ℕ) (A : SphereMap n (n + 14) w), ThreeConnected A.graph →
        ∃ i, Nonempty (A.graph ≃g (M i).graph) := by
  obtain ⟨rep,distinct,all⟩ := six_graphs_theorem n hn
  refine ⟨fun i => (rep i).v,fun i => (rep i).map,fun i => (rep i).threeConnected,distinct,?_⟩
  intro w A h
  obtain ⟨i,hi⟩ := all ⟨w,A,h⟩
  exact ⟨i,hi.graph⟩

#print axioms audit_graph_count

end Pentagulation.Six
