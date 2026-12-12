import Feigenbaum

/-!
# A normalised period-doubling fixed point and its spectrum: proofs

Each theorem of `Challenge` is proved here from the library `Feigenbaum`, which makes the same
definitions and develops the proofs.
-/

namespace Feigenbaum.Statement

open Set Filter Topology in
/-- **Lanford's theorem.**  The statement of `FeigenbaumLanfordStatement.lean`: the
period-doubling operator has a fixed point with Feigenbaum's `α`; it is unimodal with a
nondegenerate maximum; the derivative has the eigenvalue `δ`, which is simple; and apart from
`δ` the linearised operator on the normalised tangent space contracts at the rate `4/25`. -/
theorem lanford_theorem : Lanford.LanfordTheorem :=
  _root_.Feigenbaum.lanford_theorem

open Set in
/-- **The invariant splitting and the spectrum at the Feigenbaum fixed point.**  The statement
of `FeigenbaumSpectrumStatement.lean`. -/
theorem lanford_splitting_theorem : Lanford.LanfordSplittingTheorem :=
  _root_.Feigenbaum.lanford_splitting_theorem

end Feigenbaum.Statement
