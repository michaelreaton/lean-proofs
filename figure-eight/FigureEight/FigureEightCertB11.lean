import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB11`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB11_ok : colsOK (colBok cert) (10) colsB11 = true := by decide +kernel

end FigureEight.Data
