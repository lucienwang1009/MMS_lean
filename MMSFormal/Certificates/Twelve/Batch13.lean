import MMSFormal.Certificates.MomentTwelveFixedProjectCache

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

certify_projected f23k5r15 with chart_f23k5r15 giving score_f23k5r15
certify_projected f23k5r16 with chart_f23k5r16 giving score_f23k5r16
certify_projected f23k5r17 with chart_f23k5r17 giving score_f23k5r17
certify_projected f25k6r1 with chart_f25k6r1 giving score_f25k6r1

end MMSFormal.MomentTwelve.Fixed
