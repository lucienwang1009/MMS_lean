import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem upperB4_leaf0 : checkLeaf upperB4 ((drawQuarters.leaves upperB4.box).getD 0 upperB4.box) = true := by
  decide +kernel

private theorem upperB4_leaf1 : checkLeaf upperB4 ((drawQuarters.leaves upperB4.box).getD 1 upperB4.box) = true := by
  decide +kernel

private theorem upperB4_leaf2 : checkLeaf upperB4 ((drawQuarters.leaves upperB4.box).getD 2 upperB4.box) = true := by
  decide +kernel

private theorem upperB4_leaf3 : checkLeaf upperB4 ((drawQuarters.leaves upperB4.box).getD 3 upperB4.box) = true := by
  decide +kernel

theorem upperB4_pass : checkRow upperB4 drawQuarters = true := by
  apply checkRow_of_indices upperB4 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperB4_leaf0
  · exact upperB4_leaf1
  · exact upperB4_leaf2
  · exact upperB4_leaf3

private theorem upperB5_leaf0 : checkLeaf upperB5 ((drawQuarters.leaves upperB5.box).getD 0 upperB5.box) = true := by
  decide +kernel

private theorem upperB5_leaf1 : checkLeaf upperB5 ((drawQuarters.leaves upperB5.box).getD 1 upperB5.box) = true := by
  decide +kernel

private theorem upperB5_leaf2 : checkLeaf upperB5 ((drawQuarters.leaves upperB5.box).getD 2 upperB5.box) = true := by
  decide +kernel

private theorem upperB5_leaf3 : checkLeaf upperB5 ((drawQuarters.leaves upperB5.box).getD 3 upperB5.box) = true := by
  decide +kernel

theorem upperB5_pass : checkRow upperB5 drawQuarters = true := by
  apply checkRow_of_indices upperB5 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperB5_leaf0
  · exact upperB5_leaf1
  · exact upperB5_leaf2
  · exact upperB5_leaf3

end MMSFormal.OneMark.Continuous
