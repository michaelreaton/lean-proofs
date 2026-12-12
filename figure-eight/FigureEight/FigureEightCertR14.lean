import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR14`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR14_ok : colsOK (colRok cert) (19) colsR14 = true := by decide +kernel

end FigureEight.Data
