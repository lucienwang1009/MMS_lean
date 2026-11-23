import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem score_f29k6r13 (hr : f29k6r13 ∈ fixedRows) : ScoreBound f29k6r13 :=
  direct_score f29k6r13 hr (by decide +kernel)

theorem score_f29k6r14 (hr : f29k6r14 ∈ fixedRows) : ScoreBound f29k6r14 :=
  direct_score f29k6r14 hr (by decide +kernel)

theorem score_f29k6r15 (hr : f29k6r15 ∈ fixedRows) : ScoreBound f29k6r15 :=
  direct_score f29k6r15 hr (by decide +kernel)

theorem score_f29k6r16 (hr : f29k6r16 ∈ fixedRows) : ScoreBound f29k6r16 :=
  direct_score f29k6r16 hr (by decide +kernel)


end MMSFormal.MomentTwelve.Fixed
