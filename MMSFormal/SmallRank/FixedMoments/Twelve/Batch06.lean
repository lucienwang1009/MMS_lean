import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f22k5r4 : rowPass f22k5r4 = true := by decide +kernel

theorem pass_f22k5r5 : rowPass f22k5r5 = true := by decide +kernel

theorem pass_f22k5r6 : rowPass f22k5r6 = true := by decide +kernel

theorem pass_f22k5r7 : rowPass f22k5r7 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
