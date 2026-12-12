import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB13`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB13_ok : colsOK (colBok cert) (16) colsB13 = true := by decide +kernel

end FigureEight.Data
