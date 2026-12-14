import Pentagulation.PentagulationSixCoverBoundary

/-!
# Exactly six isomorphism classes even for abstract graphs
-/
namespace Pentagulation.Six
open scoped Classical

variable {n p v w : ℕ} {M : SphereMap n p v} {N : SphereMap n p w}

/-- The long face is intrinsic, so both degree counts defining the
map invariant are also graph invariants. -/
theorem Graph.invariant_eq (hc : ThreeConnected M.graph) (hc' : ThreeConnected N.graph)
    (hn : 5 < n) (g : M.graph ≃g N.graph) : invariant M = invariant N := by
  have boundary (x) : OnBoundary N (g x) ↔ OnBoundary M x := by
    exact ⟨fun h => by simpa using Graph.preserves hc' hc hn g.symm _ h,
      Graph.preserves hc hc' hn g x⟩
  obtain ⟨f,ht,-⟩ := Graph.dart_equiv g
  have deg (x) : degree N (g x) = degree M x := by
    unfold degree
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    symm
    exact Fintype.card_congr (f.subtypeEquiv (by intro d; rw [ht,g.injective.eq_iff]))
  have key {P : Fin v → Prop} {Q : Fin w → Prop} [DecidablePred P] [DecidablePred Q]
      (h : ∀ x, Q (g x) ↔ P x) :
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (g.toEquiv.subtypeEquiv fun x => (h x).symm)
  unfold invariant
  congr 1
  · exact key fun x => by rw [deg,boundary]
  · apply key
    intro x
    rw [deg,boundary]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y hy => ?_,fun h y hy => ?_⟩)
    · rw [← boundary]
      exact h _ (g.map_rel_iff.mpr hy)
    · obtain ⟨y,rfl⟩ := g.surjective y
      rw [boundary]
      exact h _ (g.map_rel_iff.mp hy)

theorem model_graph_distinct (n : ℕ) (hn : 19 ≤ n) (i j : Fin 6)
    (h : GraphIsomorphic (model n hn i) (model n hn j)) : i = j := by
  obtain ⟨g⟩ := h
  have he := Graph.invariant_eq (model n hn i).threeConnected (model n hn j).threeConnected
    (by omega) g
  rw [model_invariant,model_invariant] at he
  exact modelValue_injective he

theorem six_graphs_theorem : SixGraphsTheorem :=
  fun n hn => ⟨model n hn,model_graph_distinct n hn,cover n hn⟩

#print axioms Graph.preserves
#print axioms model_graph_distinct
#print axioms six_graphs_theorem

end Pentagulation.Six
