import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR04`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR04_ok : colsOK (colRok cert) (-11) colsR04 = true := by decide +kernel

end FigureEight.Data
