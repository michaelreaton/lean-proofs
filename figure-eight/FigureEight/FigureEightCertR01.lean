import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR01`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR01_ok : colsOK (colRok cert) (-20) colsR01 = true := by decide +kernel

end FigureEight.Data
