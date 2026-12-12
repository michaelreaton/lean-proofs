import FigureEight.FigureEightData

/-! Kernel check of the column chunk `colsR02`. -/

namespace FigureEight.Data

open FigureEight

theorem colsR02_ok : colsOK (colRok cert) (-17) colsR02 = true := by decide +kernel

end FigureEight.Data
