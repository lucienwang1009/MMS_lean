import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f32k7r9 with plan_f32k7r9 giving score_f32k7r9

certify_head_plan f32k7r10 with plan_f32k7r10 giving score_f32k7r10

certify_head_plan f32k7r11 with plan_f32k7r11 giving score_f32k7r11

certify_head_plan f32k7r12 with plan_f32k7r12 giving score_f32k7r12


end MMSFormal.MomentTwelve.Fixed
