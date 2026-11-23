import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k6r1 (hr : f29k6r1 ∈ fixedRows) : ScoreBound f29k6r1 :=
  direct_score f29k6r1 hr (by decide +kernel)

theorem score_f29k6r2 (hr : f29k6r2 ∈ fixedRows) : ScoreBound f29k6r2 :=
  direct_score f29k6r2 hr (by decide +kernel)

theorem score_f29k6r3 (hr : f29k6r3 ∈ fixedRows) : ScoreBound f29k6r3 :=
  direct_score f29k6r3 hr (by decide +kernel)

theorem score_f29k6r4 (hr : f29k6r4 ∈ fixedRows) : ScoreBound f29k6r4 :=
  direct_score f29k6r4 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
