import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR11`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR11_ok : colsOK (colRok cert) (10) colsR11 = true := by decide +kernel

end FigureEight.Data
