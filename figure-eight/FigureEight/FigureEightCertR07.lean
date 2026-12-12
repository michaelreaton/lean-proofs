import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR07`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR07_ok : colsOK (colRok cert) (-2) colsR07 = true := by decide +kernel

end FigureEight.Data
