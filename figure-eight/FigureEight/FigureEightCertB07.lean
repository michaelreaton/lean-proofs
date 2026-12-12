import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB07`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB07_ok : colsOK (colBok cert) (-2) colsB07 = true := by decide +kernel

end FigureEight.Data
