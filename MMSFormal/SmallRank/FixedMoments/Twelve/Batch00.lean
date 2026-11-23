import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f21k5r0 : rowPass f21k5r0 = true := by decide +kernel

theorem pass_f21k5r1 : rowPass f21k5r1 = true := by decide +kernel

theorem pass_f21k5r2 : rowPass f21k5r2 = true := by decide +kernel

theorem pass_f21k5r3 : rowPass f21k5r3 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
