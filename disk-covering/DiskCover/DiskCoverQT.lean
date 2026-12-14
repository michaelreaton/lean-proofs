import DiskCover.DiskCoverData

/-! # Kernel replay of the centre quadtree -/

namespace DiskCover
set_option Elab.async false

/-- Every used centre lies in the hull of a candidate mask (20,725 boxes). -/
theorem qt_ok : qt tab 30 ⟨0, 268435456, 0, 268435456⟩ 0 0 und0 = true := by
  decide +kernel

end DiskCover
