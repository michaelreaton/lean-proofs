import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB03`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB03_ok : colsOK (colBok cert) (-14) colsB03 = true := by decide +kernel

end FigureEight.Data
