import FigureEight.FigureEightData

/-! Kernel check: the derived products of the certificate. -/

namespace FigureEight.Data

open FigureEight

theorem derived_ok : derivedOK cert = true := by decide +kernel

end FigureEight.Data
