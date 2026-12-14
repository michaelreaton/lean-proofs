import Pentagulation.PentagulationLowerBridge

/-!
# The planar edge bound needed by peeling soundness: statement

A combinatorial disk is a plane map whose graph has no loops (`endpoints_ne`) and no
parallel edges (`unique_dart`). Every subgraph of such a graph on `t ≥ 3` vertices has at
most `3t - 6` edges. Darts are counted here, two per edge.

This file only states the bound, so that the proof of the bound and the construction of
peeling witnesses, which uses it for the `viable` test, can proceed separately against one
fixed statement.
-/

namespace Pentagulation.LowerBridge

/-- In every combinatorial disk, a set `S` of at least three vertices spans at most
`3 |S| - 6` edges: at most `2 (3 |S| - 6)` darts have both ends in `S`. -/
def InducedDartBound : Prop :=
  ∀ (V D F : Type) [Fintype V] [Fintype D] [Fintype F]
    [DecidableEq V] [DecidableEq D] [DecidableEq F]
    (K : Disk V D F) (S : Finset V), 3 ≤ S.card →
      (Finset.univ.filter fun d => K.tail d ∈ S ∧ K.tail (K.reverse d) ∈ S).card ≤
        2 * (3 * S.card - 6)

end Pentagulation.LowerBridge
