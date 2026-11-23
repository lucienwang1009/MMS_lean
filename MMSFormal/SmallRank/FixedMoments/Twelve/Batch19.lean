import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k6r5 (hr : f29k6r5 ∈ fixedRows) : ScoreBound f29k6r5 :=
  direct_score f29k6r5 hr (by decide +kernel)

theorem score_f29k6r6 (hr : f29k6r6 ∈ fixedRows) : ScoreBound f29k6r6 :=
  direct_score f29k6r6 hr (by decide +kernel)

theorem score_f29k6r7 (hr : f29k6r7 ∈ fixedRows) : ScoreBound f29k6r7 :=
  direct_score f29k6r7 hr (by decide +kernel)

theorem score_f29k6r8 (hr : f29k6r8 ∈ fixedRows) : ScoreBound f29k6r8 :=
  direct_score f29k6r8 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
