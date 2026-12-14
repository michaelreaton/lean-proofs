import BlockTower

/-!
# A single counterweight tower in Jung's shield architecture: proofs

Each theorem of `Challenge` is proved here from the library `BlockTower`, which makes the same
definitions and develops the proofs.
-/

namespace BlockTower.Statement

/-- **All shields.**  For every `N ≥ 52` no optimal sequence admits the scalar conditions of
a single tower on any shield. -/
theorem mainStatement : MainStatement :=
  _root_.BlockTower.mainStatement

/-- **The first two shields.**  For every `N ≥ 36` no optimal sequence admits the scalar
conditions of a single tower on shield one or two. -/
theorem shieldTwoStatement : ShieldTwoStatement :=
  _root_.BlockTower.shieldTwoStatement

/-- **The first shield.**  For every `N ≥ 22` no optimal sequence admits the scalar
conditions of a single tower on shield one. -/
theorem shieldOneStatement : ShieldOneStatement :=
  _root_.BlockTower.shieldOneStatement

end BlockTower.Statement
