import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f32k7r5 with plan_f32k7r5 giving score_f32k7r5

certify_head_plan f32k7r6 with plan_f32k7r6 giving score_f32k7r6

certify_head_plan f32k7r7 with plan_f32k7r7 giving score_f32k7r7

certify_head_plan f32k7r8 with plan_f32k7r8 giving score_f32k7r8


end MMSFormal.MomentTwelve.Fixed
