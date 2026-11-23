import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f21k5r20 : rowPass f21k5r20 = true := by decide +kernel

theorem pass_f22k5r1 : rowPass f22k5r1 = true := by decide +kernel

theorem pass_f22k5r2 : rowPass f22k5r2 = true := by decide +kernel

theorem pass_f22k5r3 : rowPass f22k5r3 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
