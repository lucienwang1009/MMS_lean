import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f31k7r2 with plan_f31k7r2 giving score_f31k7r2

certify_head_plan f31k7r3 with plan_f31k7r3 giving score_f31k7r3

certify_head_plan f31k7r4 with plan_f31k7r4 giving score_f31k7r4

certify_head_plan f31k7r5 with plan_f31k7r5 giving score_f31k7r5


end MMSFormal.MomentTwelve.Fixed
