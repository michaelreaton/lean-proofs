import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR10`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR10_ok : colsOK (colRok cert) (7) colsR10 = true := by decide +kernel

end FigureEight.Data
