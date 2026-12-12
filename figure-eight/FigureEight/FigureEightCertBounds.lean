import FigureEight.FigureEightData

/-! Kernel check: the defect and norm bounds of the certificate. -/

namespace FigureEight.Data

open FigureEight

theorem bounds_ok : boundsOK cert = true := by decide +kernel

end FigureEight.Data
