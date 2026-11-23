import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedProjectCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_projected f37k9r1 with chart_f37k9r1 giving score_f37k9r1
certify_projected f37k9r4 with chart_f37k9r4 giving score_f37k9r4

end MMSFormal.MomentTwelve.Fixed
