import DiskCover.DiskCoverSearchData

/-! # Kernel replay of the partition search -/

namespace DiskCover
set_option Elab.async false

/-- The partition search closes (19,274 nodes). -/
theorem search_ok : node tab supp tup 50 (2 ^ 42 - 1) (2 ^ 1907 - 1) 0 stream = some [] := by
  decide +kernel

end DiskCover
