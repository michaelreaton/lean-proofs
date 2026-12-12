import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR05`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR05_ok : colsOK (colRok cert) (-8) colsR05 = true := by decide +kernel

end FigureEight.Data
