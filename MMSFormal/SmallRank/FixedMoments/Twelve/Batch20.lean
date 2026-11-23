import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k6r9 (hr : f29k6r9 ∈ fixedRows) : ScoreBound f29k6r9 :=
  direct_score f29k6r9 hr (by decide +kernel)

theorem score_f29k6r10 (hr : f29k6r10 ∈ fixedRows) : ScoreBound f29k6r10 :=
  direct_score f29k6r10 hr (by decide +kernel)

theorem score_f29k6r11 (hr : f29k6r11 ∈ fixedRows) : ScoreBound f29k6r11 :=
  direct_score f29k6r11 hr (by decide +kernel)

theorem score_f29k6r12 (hr : f29k6r12 ∈ fixedRows) : ScoreBound f29k6r12 :=
  direct_score f29k6r12 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
