import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k6r17 (hr : f29k6r17 ∈ fixedRows) : ScoreBound f29k6r17 :=
  direct_score f29k6r17 hr (by decide +kernel)

theorem score_f29k7r1 (hr : f29k7r1 ∈ fixedRows) : ScoreBound f29k7r1 :=
  direct_score f29k7r1 hr (by decide +kernel)

theorem score_f29k7r2 (hr : f29k7r2 ∈ fixedRows) : ScoreBound f29k7r2 :=
  direct_score f29k7r2 hr (by decide +kernel)

theorem score_f29k7r3 (hr : f29k7r3 ∈ fixedRows) : ScoreBound f29k7r3 :=
  direct_score f29k7r3 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
