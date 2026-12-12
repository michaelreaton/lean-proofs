import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB12`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB12_ok : colsOK (colBok cert) (13) colsB12 = true := by decide +kernel

end FigureEight.Data
