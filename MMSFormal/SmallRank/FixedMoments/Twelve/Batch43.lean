import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f33k7r16 with plan_f33k7r16 giving score_f33k7r16

certify_head_plan f33k7r17 with plan_f33k7r17 giving score_f33k7r17

certify_head_plan f34k7r1 with plan_f34k7r1 giving score_f34k7r1

certify_head_plan f34k7r2 with plan_f34k7r2 giving score_f34k7r2


end MMSFormal.MomentTwelve.Fixed
