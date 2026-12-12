import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB09`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB09_ok : colsOK (colBok cert) (4) colsB09 = true := by decide +kernel

end FigureEight.Data
