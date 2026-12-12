import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR03`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR03_ok : colsOK (colRok cert) (-14) colsR03 = true := by decide +kernel

end FigureEight.Data
