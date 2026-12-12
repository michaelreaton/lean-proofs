import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR08`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR08_ok : colsOK (colRok cert) (1) colsR08 = true := by decide +kernel

end FigureEight.Data
