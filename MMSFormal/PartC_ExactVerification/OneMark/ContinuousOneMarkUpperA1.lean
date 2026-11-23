import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem upperA1_leaf0 : checkLeaf upperA1 ((drawQuarters.leaves upperA1.box).getD 0 upperA1.box) = true := by
  decide +kernel

private theorem upperA1_leaf1 : checkLeaf upperA1 ((drawQuarters.leaves upperA1.box).getD 1 upperA1.box) = true := by
  decide +kernel

private theorem upperA1_leaf2 : checkLeaf upperA1 ((drawQuarters.leaves upperA1.box).getD 2 upperA1.box) = true := by
  decide +kernel

private theorem upperA1_leaf3 : checkLeaf upperA1 ((drawQuarters.leaves upperA1.box).getD 3 upperA1.box) = true := by
  decide +kernel

theorem upperA1_pass : checkRow upperA1 drawQuarters = true := by
  apply checkRow_of_indices upperA1 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperA1_leaf0
  · exact upperA1_leaf1
  · exact upperA1_leaf2
  · exact upperA1_leaf3

private theorem upperA2_leaf0 : checkLeaf upperA2 ((drawQuarters.leaves upperA2.box).getD 0 upperA2.box) = true := by
  decide +kernel

private theorem upperA2_leaf1 : checkLeaf upperA2 ((drawQuarters.leaves upperA2.box).getD 1 upperA2.box) = true := by
  decide +kernel

private theorem upperA2_leaf2 : checkLeaf upperA2 ((drawQuarters.leaves upperA2.box).getD 2 upperA2.box) = true := by
  decide +kernel

private theorem upperA2_leaf3 : checkLeaf upperA2 ((drawQuarters.leaves upperA2.box).getD 3 upperA2.box) = true := by
  decide +kernel

theorem upperA2_pass : checkRow upperA2 drawQuarters = true := by
  apply checkRow_of_indices upperA2 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperA2_leaf0
  · exact upperA2_leaf1
  · exact upperA2_leaf2
  · exact upperA2_leaf3

private theorem upperA3_leaf0 : checkLeaf upperA3 ((drawQuarters.leaves upperA3.box).getD 0 upperA3.box) = true := by
  decide +kernel

private theorem upperA3_leaf1 : checkLeaf upperA3 ((drawQuarters.leaves upperA3.box).getD 1 upperA3.box) = true := by
  decide +kernel

private theorem upperA3_leaf2 : checkLeaf upperA3 ((drawQuarters.leaves upperA3.box).getD 2 upperA3.box) = true := by
  decide +kernel

private theorem upperA3_leaf3 : checkLeaf upperA3 ((drawQuarters.leaves upperA3.box).getD 3 upperA3.box) = true := by
  decide +kernel

theorem upperA3_pass : checkRow upperA3 drawQuarters = true := by
  apply checkRow_of_indices upperA3 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperA3_leaf0
  · exact upperA3_leaf1
  · exact upperA3_leaf2
  · exact upperA3_leaf3

end MMSFormal.OneMark.Continuous
