import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedFast

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f35k8r0 : fastPass f35k8r0 = true := by decide +kernel

theorem pass_f35k8r1 : fastPass f35k8r1 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
