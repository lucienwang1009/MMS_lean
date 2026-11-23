import MMSFormal.Certificates.MomentTwelveFixedProjectCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_projected f25k6r6 with chart_f25k6r6 giving score_f25k6r6
certify_projected f25k6r7 with chart_f25k6r7 giving score_f25k6r7
certify_projected f25k6r8 with chart_f25k6r8 giving score_f25k6r8
certify_projected f25k6r9 with chart_f25k6r9 giving score_f25k6r9

end MMSFormal.MomentTwelve.Fixed
