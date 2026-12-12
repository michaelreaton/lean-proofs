import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR13`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR13_ok : colsOK (colRok cert) (16) colsR13 = true := by decide +kernel

end FigureEight.Data
