import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f34k7r15 (hr : f34k7r15 ∈ fixedRows) : ScoreBound f34k7r15 :=
  direct_score f34k7r15 hr (by decide +kernel)

end MMSFormal.MomentTwelve.Fixed
