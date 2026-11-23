import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f38k9r1 (hr : f38k9r1 ∈ fixedRows) : ScoreBound f38k9r1 :=
  direct_score f38k9r1 hr (by decide +kernel)

theorem score_f38k9r3 (hr : f38k9r3 ∈ fixedRows) : ScoreBound f38k9r3 :=
  direct_score f38k9r3 hr (by decide +kernel)

end MMSFormal.MomentTwelve.Fixed
