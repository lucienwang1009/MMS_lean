import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveSampling

namespace MMSFormal.MomentTwelve

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem correct_10 : coefficientsCorrect 10 = true := by decide +kernel

end MMSFormal.MomentTwelve
