import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks0
import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks1
import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks2
import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks3
import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks4
import MMSFormal.PartB_AveragedMoments.UniformBounds.Checks5

namespace MMSFormal.Edition24.Sextic.Uniform

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem guards (i : Fin 12) : (row i).guard = true := by fin_cases i <;> decide +kernel

private theorem passes (i : Fin 12) : (row i).checked = true := by
  fin_cases i
  · exact row0_checked
  · exact row1_checked
  · exact row2_checked
  · exact row3_checked
  · exact row4_checked
  · exact row5_checked
  · exact row6_checked
  · exact row7_checked
  · exact row8_checked
  · exact row9_checked
  · exact row10_checked
  · exact row11_checked

theorem population {α : Type*} [DecidableEq α] {n k : ℕ} (i : Fin 12)
    (P : TwoMark.Population α n k) (rank : (row i).K ≤ k) (pl : ((row i).l:ℝ) ≤ (k:ℝ)/n)
    (pu : (k:ℝ)/n ≤ (row i).u) (hM : P.M ≤ (row i).cap)
    (hD : ((row i).d:ℝ) ≤ P.D) (hD' : P.D ≤ (row i).e) : (k:ℝ)/n ≤ P.F :=
  (row i).population (guards i) (passes i) P rank pl pu hM hD hD'

end MMSFormal.Edition24.Sextic.Uniform
