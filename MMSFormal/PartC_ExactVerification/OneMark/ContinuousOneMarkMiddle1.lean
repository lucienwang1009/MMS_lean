import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeafIndices
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkMid2Leaf6

namespace MMSFormal.OneMark.Continuous

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem mid1_leaf0 : checkLeaf mid1 ((drawQuarters.leaves mid1.box).getD 0 mid1.box) = true := by
  decide +kernel

private theorem mid1_leaf1 : checkLeaf mid1 ((drawQuarters.leaves mid1.box).getD 1 mid1.box) = true := by
  decide +kernel

private theorem mid1_leaf2 : checkLeaf mid1 ((drawQuarters.leaves mid1.box).getD 2 mid1.box) = true := by
  decide +kernel

private theorem mid1_leaf3 : checkLeaf mid1 ((drawQuarters.leaves mid1.box).getD 3 mid1.box) = true := by
  decide +kernel

theorem mid1_pass : checkRow mid1 drawQuarters = true := by
  apply checkRow_of_indices mid1 drawQuarters 4 rfl
  intro i
  fin_cases i
  · exact mid1_leaf0
  · exact mid1_leaf1
  · exact mid1_leaf2
  · exact mid1_leaf3

private theorem mid2_leaf0 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 0 mid2.box) = true := by
  decide +kernel

private theorem mid2_leaf1 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 1 mid2.box) = true := by
  decide +kernel

private theorem mid2_leaf2 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 2 mid2.box) = true := by
  decide +kernel

private theorem mid2_leaf3 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 3 mid2.box) = true := by
  decide +kernel

private theorem mid2_leaf4 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 4 mid2.box) = true := by
  decide +kernel

private theorem mid2_leaf5 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 5 mid2.box) = true := by
  decide +kernel

theorem mid2_pass : checkRow mid2 refinedDraws = true := by
  apply checkRow_of_indices mid2 refinedDraws 7 rfl
  intro i
  fin_cases i
  · exact mid2_leaf0
  · exact mid2_leaf1
  · exact mid2_leaf2
  · exact mid2_leaf3
  · exact mid2_leaf4
  · exact mid2_leaf5
  · exact mid2_leaf6

end MMSFormal.OneMark.Continuous
