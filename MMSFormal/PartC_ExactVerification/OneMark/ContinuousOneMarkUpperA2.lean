import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem upperA4_leaf0 : checkLeaf upperA4 ((drawQuarters.leaves upperA4.box).getD 0 upperA4.box) = true := by
  decide +kernel

private theorem upperA4_leaf1 : checkLeaf upperA4 ((drawQuarters.leaves upperA4.box).getD 1 upperA4.box) = true := by
  decide +kernel

private theorem upperA4_leaf2 : checkLeaf upperA4 ((drawQuarters.leaves upperA4.box).getD 2 upperA4.box) = true := by
  decide +kernel

private theorem upperA4_leaf3 : checkLeaf upperA4 ((drawQuarters.leaves upperA4.box).getD 3 upperA4.box) = true := by
  decide +kernel

theorem upperA4_pass : checkRow upperA4 drawQuarters = true := by
  apply checkRow_of_indices upperA4 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperA4_leaf0
  · exact upperA4_leaf1
  · exact upperA4_leaf2
  · exact upperA4_leaf3

private theorem upperA5_leaf0 : checkLeaf upperA5 ((drawQuarters.leaves upperA5.box).getD 0 upperA5.box) = true := by
  decide +kernel

private theorem upperA5_leaf1 : checkLeaf upperA5 ((drawQuarters.leaves upperA5.box).getD 1 upperA5.box) = true := by
  decide +kernel

private theorem upperA5_leaf2 : checkLeaf upperA5 ((drawQuarters.leaves upperA5.box).getD 2 upperA5.box) = true := by
  decide +kernel

private theorem upperA5_leaf3 : checkLeaf upperA5 ((drawQuarters.leaves upperA5.box).getD 3 upperA5.box) = true := by
  decide +kernel

theorem upperA5_pass : checkRow upperA5 drawQuarters = true := by
  apply checkRow_of_indices upperA5 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact upperA5_leaf0
  · exact upperA5_leaf1
  · exact upperA5_leaf2
  · exact upperA5_leaf3

end MMSFormal.OneMark.Continuous
