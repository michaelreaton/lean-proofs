import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB08`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB08_ok : colsOK (colBok cert) (1) colsB08 = true := by decide +kernel

end FigureEight.Data
