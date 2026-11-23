import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f41k10r0 with plan_f41k10r0 giving score_f41k10r0

certify_head_plan f41k10r1 with plan_f41k10r1 giving score_f41k10r1

end MMSFormal.MomentTwelve.Fixed
