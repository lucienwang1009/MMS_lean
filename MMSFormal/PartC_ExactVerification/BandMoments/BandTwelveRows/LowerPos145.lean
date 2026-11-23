import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveMarkedRecover
import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveKernel
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveStage

namespace MMSFormal.MomentTwelve.Band.LowerPos145
open Archive Bernstein
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

build_mark_cache lowerPos145 as cache with cache_eq
check_draw_blocks cache as blocks

theorem checked (q : DrawIndex) : checkMarked lowerPos145 q = true :=
  marked_of_cache lowerPos145 cache cache_eq (by_blocks _ blocks) q

end MMSFormal.MomentTwelve.Band.LowerPos145
