import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB10`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB10_ok : colsOK (colBok cert) (7) colsB10 = true := by decide +kernel

end FigureEight.Data
