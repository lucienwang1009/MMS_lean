import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f32k7r1 with plan_f32k7r1 giving score_f32k7r1

certify_head_plan f32k7r2 with plan_f32k7r2 giving score_f32k7r2

certify_head_plan f32k7r3 with plan_f32k7r3 giving score_f32k7r3

certify_head_plan f32k7r4 with plan_f32k7r4 giving score_f32k7r4


end MMSFormal.MomentTwelve.Fixed
