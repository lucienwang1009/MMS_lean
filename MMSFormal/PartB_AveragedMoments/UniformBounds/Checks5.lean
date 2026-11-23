import MMSFormal.PartB_AveragedMoments.UniformBounds.Data

namespace MMSFormal.Edition24.Sextic.Uniform

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem row10_checked : (row 10).checked = true := by
  apply decide_eq_true
  intro x t
  fin_cases x <;> fin_cases t <;> decide +kernel

theorem row11_checked : (row 11).checked = true := by
  apply decide_eq_true
  intro x t
  fin_cases x <;> fin_cases t <;> decide +kernel

end MMSFormal.Edition24.Sextic.Uniform
