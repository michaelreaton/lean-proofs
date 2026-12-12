import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsB02`. -/

namespace FigureEight.Data

open FigureEight

theorem colsB02_ok : colsOK (colBok cert) (-17) colsB02 = true := by decide +kernel

end FigureEight.Data
