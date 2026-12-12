import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR09`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR09_ok : colsOK (colRok cert) (4) colsR09 = true := by decide +kernel

end FigureEight.Data
