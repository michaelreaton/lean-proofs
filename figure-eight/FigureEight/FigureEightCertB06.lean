import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB06`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB06_ok : colsOK (colBok cert) (-5) colsB06 = true := by decide +kernel

end FigureEight.Data
