import FigureEight.FigureEightData

/-! Kernel check: the tail bounds of the certificate. -/

namespace FigureEight.Data

open FigureEight

theorem tail_ok : tailOK cert = true := by decide +kernel

theorem lengthB_ok : cert.colsB.length = 2 * cert.N + 1 := by decide +kernel

theorem lengthR_ok : cert.colsR.length = 2 * cert.N + 1 := by decide +kernel

end FigureEight.Data
