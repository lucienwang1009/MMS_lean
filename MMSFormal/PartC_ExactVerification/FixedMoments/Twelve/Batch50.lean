import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedFast

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f35k8r2 : fastPass f35k8r2 = true := by decide +kernel

theorem pass_f35k8r4 : fastPass f35k8r4 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
