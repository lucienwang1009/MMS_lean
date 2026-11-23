import MMSFormal.PartC_ExactVerification.FixedMoments.FixedZero

namespace MMSFormal.MomentTwelve.Fixed
open Archive
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem zero_f23k5r0 : zeroPass f23k5r0 = true := by decide +kernel

theorem zero_f30k7r0 : zeroPass f30k7r0 = true := by decide +kernel

end MMSFormal.MomentTwelve.Fixed
