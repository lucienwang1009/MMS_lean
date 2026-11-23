import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeaf

namespace MMSFormal.OneMark.Continuous

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mid2_leaf6 : checkLeaf mid2 ((refinedDraws.leaves mid2.box).getD 6 mid2.box) = true :=
  by decide +kernel

end MMSFormal.OneMark.Continuous
