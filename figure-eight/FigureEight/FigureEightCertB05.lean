import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB05`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB05_ok : colsOK (colBok cert) (-8) colsB05 = true := by decide +kernel

end FigureEight.Data
