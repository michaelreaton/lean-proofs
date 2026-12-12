import UnilluminableRooms

/-!
# Side counts and assembly graphs on the de Winter–Tokarsky tiling: proofs

Each theorem of `Challenge` is proved here from the library `UnilluminableRooms`, which makes the same
definitions and develops the proofs.
-/

namespace UnilluminableRooms.Statement

open Sources Snake in
/-- The same in the paper's geometric terms. -/
theorem isLeast_geomSideCountsSources {n : ℕ} (hn : 0 < n) :
    IsLeast (geomSideCountsSources n) (12 * n) :=
  _root_.UnilluminableRooms.isLeast_geomSideCountsSources hn

/-- The least number of sides of a geometric room on the triangle tiling with at
least two sources and any number of posts is ten. -/
theorem geom_isLeast : IsLeast geomSideCounts 10 :=
  _root_.UnilluminableRooms.geom_isLeast

end UnilluminableRooms.Statement

namespace UnilluminableRooms.Assembly.Statement

/-- (a) A finite tree is a graph of an assembly iff it is an induced subgraph of the grid. -/
theorem treeClassification : TreeClassification :=
  _root_.UnilluminableRooms.Assembly.treeClassification

/-- Necessity: the graph of an assembly is connected and an induced subgraph of the grid. -/
theorem graphNecessity : GraphNecessity :=
  _root_.UnilluminableRooms.Assembly.graphNecessity

/-- (c), first half: every finite nonempty connected induced subgraph of the grid without a
unit square is a graph of an assembly. -/
theorem squareFreeOccurs : SquareFreeOccurs :=
  _root_.UnilluminableRooms.Assembly.squareFreeOccurs

/-- (c), second half: the `2 × 3` grid is not a graph of an assembly. -/
theorem ladderDoesNotOccur : LadderDoesNotOccur :=
  _root_.UnilluminableRooms.Assembly.ladderDoesNotOccur

end UnilluminableRooms.Assembly.Statement
