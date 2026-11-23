import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f21k5r12 : rowPass f21k5r12 = true := by decide +kernel

theorem pass_f21k5r13 : rowPass f21k5r13 = true := by decide +kernel

theorem pass_f21k5r14 : rowPass f21k5r14 = true := by decide +kernel

theorem pass_f21k5r15 : rowPass f21k5r15 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
