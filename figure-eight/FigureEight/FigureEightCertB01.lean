import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB01`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB01_ok : colsOK (colBok cert) (-20) colsB01 = true := by decide +kernel

end FigureEight.Data
