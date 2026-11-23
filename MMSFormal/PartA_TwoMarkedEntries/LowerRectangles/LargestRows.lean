import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondRows

namespace MMSFormal.Edition24.Largest
open Second

/-- Three boxes for the D<M half of the largest lower rectangle. In the third
box M≥31/20 follows from D≥6/5 and M-D≥7/20. -/
def rows : Fin 3 → Row
  | 0 => ⟨false,2/9,6/25,0,6/275,3/2,8/5,6/5,8/5,0,2/5,3,199/1000,3153/1000,5661/1000,1092/10000,909/1000,0⟩
  | 1 => ⟨false,6/25,1/4,0,1/44,3/2,8/5,6/5,8/5,0,7/20,3,1/5,3,6227/1000,1089/10000,931/1000,0⟩
  | 2 => ⟨false,6/25,1/4,0,1/44,31/20,8/5,6/5,8/5,7/20,2/5,3,217/1000,3,7174/1000,1039/10000,950/1000,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked (r : Fin 3) (i : Fin 7) : (rows r).check i=true := by
  fin_cases r <;> fin_cases i <;> decide +kernel

theorem arithmetic (r : Fin 3) : (rows r).Arithmetic := by
  fin_cases r <;> norm_num [rows,Row.Arithmetic,Row.negScore]

end MMSFormal.Edition24.Largest
