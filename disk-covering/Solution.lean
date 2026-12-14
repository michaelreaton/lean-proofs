import DiskCover

/-!
# Forty-two points that disjoint unit disks cannot cover: proofs

Each theorem of `Challenge` is proved here from the library `DiskCover`, which makes the same
definitions and develops the proofs.
-/

namespace DiskCover.Statement

/-- **Main theorem.**  Every assignment of centres to the 42 points whose distinct values are at
least 2 apart leaves some point at distance more than 1 from its centre. -/
theorem noSeparatedAssignment : NoSeparatedAssignment :=
  _root_.DiskCover.noSeparatedAssignment

/-- No family of closed unit disks with pairwise disjoint interiors covers the 42 points. -/
theorem notCoverableClosed : NotCoverableClosed.{u} :=
  _root_.DiskCover.notCoverableClosed

/-- **Upper bound.**  `σ ≤ 41`: every `n` such that all `n`-point sets of the plane are
coverable is at most 41. -/
theorem sigmaAtMost41 : SigmaAtMost41 :=
  _root_.DiskCover.sigmaAtMost41

/-- `σ ≤ 41` with `σ` read as the supremum of the same set of `n`. -/
theorem sigmaSSupAtMost41 : SigmaSSupAtMost41 :=
  _root_.DiskCover.sigmaSSupAtMost41

open Metric in
/-- **Positive control.**  The 41 points other than the last one are coverable: three
pairwise disjoint open unit disks cover them. -/
theorem positiveControl : PositiveControl :=
  _root_.DiskCover.positiveControl

end DiskCover.Statement
