import MMSFormal.PartB_AveragedMoments.UniformBounds.Data

namespace MMSFormal.Edition24.Sextic.Uniform

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem row0_checked : (row 0).checked = true := by
  apply decide_eq_true
  intro x t
  fin_cases x <;> fin_cases t <;> decide +kernel

theorem row1_checked : (row 1).checked = true := by
  apply decide_eq_true
  intro x t
  fin_cases x <;> fin_cases t <;> decide +kernel

end MMSFormal.Edition24.Sextic.Uniform
