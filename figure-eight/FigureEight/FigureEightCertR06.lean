import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR06`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR06_ok : colsOK (colRok cert) (-5) colsR06 = true := by decide +kernel

end FigureEight.Data
