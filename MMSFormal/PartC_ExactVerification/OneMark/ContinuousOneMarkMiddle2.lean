import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem mid3_leaf0 : checkLeaf mid3 ((drawQuarters.leaves mid3.box).getD 0 mid3.box) = true := by
  decide +kernel

private theorem mid3_leaf1 : checkLeaf mid3 ((drawQuarters.leaves mid3.box).getD 1 mid3.box) = true := by
  decide +kernel

private theorem mid3_leaf2 : checkLeaf mid3 ((drawQuarters.leaves mid3.box).getD 2 mid3.box) = true := by
  decide +kernel

private theorem mid3_leaf3 : checkLeaf mid3 ((drawQuarters.leaves mid3.box).getD 3 mid3.box) = true := by
  decide +kernel

theorem mid3_pass : checkRow mid3 drawQuarters = true := by
  apply checkRow_of_indices mid3 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact mid3_leaf0
  · exact mid3_leaf1
  · exact mid3_leaf2
  · exact mid3_leaf3

private theorem mid4_leaf0 : checkLeaf mid4 ((drawQuarters.leaves mid4.box).getD 0 mid4.box) = true := by
  decide +kernel

private theorem mid4_leaf1 : checkLeaf mid4 ((drawQuarters.leaves mid4.box).getD 1 mid4.box) = true := by
  decide +kernel

private theorem mid4_leaf2 : checkLeaf mid4 ((drawQuarters.leaves mid4.box).getD 2 mid4.box) = true := by
  decide +kernel

private theorem mid4_leaf3 : checkLeaf mid4 ((drawQuarters.leaves mid4.box).getD 3 mid4.box) = true := by
  decide +kernel

theorem mid4_pass : checkRow mid4 drawQuarters = true := by
  apply checkRow_of_indices mid4 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact mid4_leaf0
  · exact mid4_leaf1
  · exact mid4_leaf2
  · exact mid4_leaf3

private theorem mid5_leaf0 : checkLeaf mid5 ((drawQuarters.leaves mid5.box).getD 0 mid5.box) = true := by
  decide +kernel

private theorem mid5_leaf1 : checkLeaf mid5 ((drawQuarters.leaves mid5.box).getD 1 mid5.box) = true := by
  decide +kernel

private theorem mid5_leaf2 : checkLeaf mid5 ((drawQuarters.leaves mid5.box).getD 2 mid5.box) = true := by
  decide +kernel

private theorem mid5_leaf3 : checkLeaf mid5 ((drawQuarters.leaves mid5.box).getD 3 mid5.box) = true := by
  decide +kernel

theorem mid5_pass : checkRow mid5 drawQuarters = true := by
  apply checkRow_of_indices mid5 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact mid5_leaf0
  · exact mid5_leaf1
  · exact mid5_leaf2
  · exact mid5_leaf3

end MMSFormal.OneMark.Continuous
