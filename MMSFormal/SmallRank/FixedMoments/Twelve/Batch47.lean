import MMSFormal.SmallRank.FixedMoments.Twelve.F34K7R15
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_head_plan f34k7r16 with plan_f34k7r16 giving score_f34k7r16

certify_head_plan f34k7r17 with plan_f34k7r17 giving score_f34k7r17


end MMSFormal.MomentTwelve.Fixed
