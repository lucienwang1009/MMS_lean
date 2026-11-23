import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveSampling

namespace MMSFormal.MomentTwelve

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem correct_0 : coefficientsCorrect 0 = true := by decide +kernel
theorem correct_1 : coefficientsCorrect 1 = true := by decide +kernel
theorem correct_2 : coefficientsCorrect 2 = true := by decide +kernel
theorem correct_3 : coefficientsCorrect 3 = true := by decide +kernel
theorem correct_4 : coefficientsCorrect 4 = true := by decide +kernel
theorem correct_5 : coefficientsCorrect 5 = true := by decide +kernel
theorem correct_6 : coefficientsCorrect 6 = true := by decide +kernel
theorem correct_7 : coefficientsCorrect 7 = true := by decide +kernel
theorem correct_8 : coefficientsCorrect 8 = true := by decide +kernel
theorem correct_9 : coefficientsCorrect 9 = true := by decide +kernel

end MMSFormal.MomentTwelve
