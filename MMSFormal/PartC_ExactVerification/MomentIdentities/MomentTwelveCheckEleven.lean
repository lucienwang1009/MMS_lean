import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveSampling

namespace MMSFormal.MomentTwelve

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem correct_11 : coefficientsCorrect 11 = true := by decide +kernel

end MMSFormal.MomentTwelve
