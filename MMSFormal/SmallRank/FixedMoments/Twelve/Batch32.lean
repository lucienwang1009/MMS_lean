import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f31k7r6 with plan_f31k7r6 giving score_f31k7r6

certify_head_plan f31k7r7 with plan_f31k7r7 giving score_f31k7r7

certify_head_plan f31k7r8 with plan_f31k7r8 giving score_f31k7r8

certify_head_plan f31k7r9 with plan_f31k7r9 giving score_f31k7r9


end MMSFormal.MomentTwelve.Fixed
