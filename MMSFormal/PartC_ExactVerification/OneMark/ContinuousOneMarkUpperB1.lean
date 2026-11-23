import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem upperB1_leaf0 : checkLeaf upperB1 ((drawQuarters.leaves upperB1.box).getD 0 upperB1.box) = true := by
  decide +kernel

private theorem upperB1_leaf1 : checkLeaf upperB1 ((drawQuarters.leaves upperB1.box).getD 1 upperB1.box) = true := by
  decide +kernel

private theorem upperB1_leaf2 : checkLeaf upperB1 ((drawQuarters.leaves upperB1.box).getD 2 upperB1.box) = true := by
  decide +kernel

private theorem upperB1_leaf3 : checkLeaf upperB1 ((drawQuarters.leaves upperB1.box).getD 3 upperB1.box) = true := by
  decide +kernel

theorem upperB1_pass : checkRow upperB1 drawQuarters = true := by
  apply checkRow_of_indices upperB1 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperB1_leaf0
  · exact upperB1_leaf1
  · exact upperB1_leaf2
  · exact upperB1_leaf3

private theorem upperB2_leaf0 : checkLeaf upperB2 ((drawQuarters.leaves upperB2.box).getD 0 upperB2.box) = true := by
  decide +kernel

private theorem upperB2_leaf1 : checkLeaf upperB2 ((drawQuarters.leaves upperB2.box).getD 1 upperB2.box) = true := by
  decide +kernel

private theorem upperB2_leaf2 : checkLeaf upperB2 ((drawQuarters.leaves upperB2.box).getD 2 upperB2.box) = true := by
  decide +kernel

private theorem upperB2_leaf3 : checkLeaf upperB2 ((drawQuarters.leaves upperB2.box).getD 3 upperB2.box) = true := by
  decide +kernel

theorem upperB2_pass : checkRow upperB2 drawQuarters = true := by
  apply checkRow_of_indices upperB2 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperB2_leaf0
  · exact upperB2_leaf1
  · exact upperB2_leaf2
  · exact upperB2_leaf3

private theorem upperB3_leaf0 : checkLeaf upperB3 ((drawQuarters.leaves upperB3.box).getD 0 upperB3.box) = true := by
  decide +kernel

private theorem upperB3_leaf1 : checkLeaf upperB3 ((drawQuarters.leaves upperB3.box).getD 1 upperB3.box) = true := by
  decide +kernel

private theorem upperB3_leaf2 : checkLeaf upperB3 ((drawQuarters.leaves upperB3.box).getD 2 upperB3.box) = true := by
  decide +kernel

private theorem upperB3_leaf3 : checkLeaf upperB3 ((drawQuarters.leaves upperB3.box).getD 3 upperB3.box) = true := by
  decide +kernel

theorem upperB3_pass : checkRow upperB3 drawQuarters = true := by
  apply checkRow_of_indices upperB3 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperB3_leaf0
  · exact upperB3_leaf1
  · exact upperB3_leaf2
  · exact upperB3_leaf3

end MMSFormal.OneMark.Continuous
