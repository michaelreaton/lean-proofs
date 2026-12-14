import LatinImbalance

/-!
# The limiting cubic imbalance of Latin rectangles: proofs

Each theorem of `Challenge` is proved here from the library `LatinImbalance`, which makes the same
definitions and develops the proofs.
-/

namespace LatinImbalanceFull.Statement

open LatinImbalance Filter in
open scoped Topology in
variable {k n : ℕ} in
/-- **The limit and its rate.**  For every `k ≥ 1`, `B k n / n³` converges to
`coefficient k`, which is at least `1/12` (Valiyaparampil's constant, re-proved), and
`coefficient k − 5k/(6n) ≤ B k n / n³ ≤ coefficient k + k/(2√n) + 2k²/n` for every
`n ≥ k`.  The bounds `coefficient k ≤ 6` and `17/2` in `LimitStatement` are superseded
by `refinement`. -/
theorem main : LimitStatement :=
  _root_.LatinImbalanceFull.main

open LatinImbalance in
/-- **A bound independent of the row count.**  `coefficient` is subadditive,
`coefficient k ≤ (2/3) Φ(k)` and `coefficient k ≤ 2` for every `k ≥ 1`, and
`B k n ≤ 9/2 · n³` for `n ≥ k²` and `B k n ≤ 6 n³` for `3n ≥ 2k²`. -/
theorem refinement : RefinementStatement :=
  _root_.LatinImbalanceFull.refinement

open LatinImbalance Finset in
variable {k n : ℕ} in
/-- **Repair.**  Any `k` permutations of `[n]`, `k ≤ n`, can be changed into the rows of a
`k × n` Latin rectangle while moving every entry by at most `2(k − 1)` columns. -/
theorem repair : RepairStatement :=
  _root_.LatinImbalanceFull.repair

end LatinImbalanceFull.Statement
