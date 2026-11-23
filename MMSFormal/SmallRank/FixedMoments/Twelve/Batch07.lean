import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pass_f22k5r8 : rowPass f22k5r8 = true := by decide +kernel

theorem pass_f22k5r9 : rowPass f22k5r9 = true := by decide +kernel

theorem pass_f22k5r10 : rowPass f22k5r10 = true := by decide +kernel

theorem pass_f22k5r11 : rowPass f22k5r11 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
