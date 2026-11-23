import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f43k10r1 with plan_f43k10r1 giving score_f43k10r1

certify_head_plan f43k10r2 with plan_f43k10r2 giving score_f43k10r2

certify_head_plan f43k10r4 with plan_f43k10r4 giving score_f43k10r4

end MMSFormal.MomentTwelve.Fixed
