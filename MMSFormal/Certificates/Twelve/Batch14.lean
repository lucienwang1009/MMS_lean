import MMSFormal.Certificates.MomentTwelveFixedProjectCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_projected f25k6r2 with chart_f25k6r2 giving score_f25k6r2
certify_projected f25k6r3 with chart_f25k6r3 giving score_f25k6r3
certify_projected f25k6r4 with chart_f25k6r4 giving score_f25k6r4
certify_projected f25k6r5 with chart_f25k6r5 giving score_f25k6r5

end MMSFormal.MomentTwelve.Fixed
