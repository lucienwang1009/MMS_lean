import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k7r4 (hr : f29k7r4 ∈ fixedRows) : ScoreBound f29k7r4 :=
  direct_score f29k7r4 hr (by decide +kernel)

theorem score_f29k7r5 (hr : f29k7r5 ∈ fixedRows) : ScoreBound f29k7r5 :=
  direct_score f29k7r5 hr (by decide +kernel)

theorem score_f29k7r6 (hr : f29k7r6 ∈ fixedRows) : ScoreBound f29k7r6 :=
  direct_score f29k7r6 hr (by decide +kernel)

theorem score_f29k7r7 (hr : f29k7r7 ∈ fixedRows) : ScoreBound f29k7r7 :=
  direct_score f29k7r7 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
