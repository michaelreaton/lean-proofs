import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB04`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB04_ok : colsOK (colBok cert) (-11) colsB04 = true := by decide +kernel

end FigureEight.Data
