import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f32k7r13 with plan_f32k7r13 giving score_f32k7r13

certify_head_plan f32k7r14 with plan_f32k7r14 giving score_f32k7r14

certify_head_plan f32k7r15 with plan_f32k7r15 giving score_f32k7r15

certify_head_plan f32k7r16 with plan_f32k7r16 giving score_f32k7r16


end MMSFormal.MomentTwelve.Fixed
