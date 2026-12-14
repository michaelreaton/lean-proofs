import DiskCover.DiskCoverData
import DiskCover.DiskCoverSound
import DiskCover.DiskCoverStatement

/-! # Kernel checks of the mask and point tables -/

namespace DiskCover
set_option Elab.async false

theorem nMasks_eq : nMasks = 1907 := rfl

theorem keys_ok : tab.keys = List.range nMasks := by decide +kernel

theorem supp_ok : suppCheck tab supp nMasks = true := by decide +kernel

theorem recs_ok : (List.range nMasks).all (recCheck tab) = true := by decide +kernel

theorem und_ok : und0.all (fun e => decide (e.1 < 42) && ptT.get e.1 == some (e.2.1, e.2.2)) =
    true := by decide +kernel

theorem undAll_ok : (List.range 42).all (fun j => (und0.map (·.1)).contains j) = true := by
  decide +kernel

theorem ptRange_ok : (List.range 42).all (fun j => match ptT.get j with
    | some (x, y) => decide (65536000 ≤ x ∧ x + 65536000 ≤ 268435456 ∧ 65536000 ≤ y ∧
        y + 65536000 ≤ 268435456)
    | none => false) = true := by decide +kernel

/-- The scaled point table is the statement's point list. -/
theorem ptT_ok : (List.finRange 42).all (fun j =>
    decide (0 ≤ 65536 * (pts j).1 + 134217728) && decide (0 ≤ 65536 * (pts j).2 + 134217728) &&
    ptT.get j == some ((65536 * (pts j).1 + 134217728).toNat,
      (65536 * (pts j).2 + 134217728).toNat)) = true := by decide +kernel

end DiskCover
