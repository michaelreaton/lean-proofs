import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB14`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB14_ok : colsOK (colBok cert) (19) colsB14 = true := by decide +kernel

end FigureEight.Data
