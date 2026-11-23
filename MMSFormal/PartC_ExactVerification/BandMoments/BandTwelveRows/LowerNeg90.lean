import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveMarkedRecover
import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveKernel
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveStage

namespace MMSFormal.MomentTwelve.Band.LowerNeg90
open Archive Bernstein
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

build_mark_cache lowerNeg90 as cache with cache_eq
check_draw_blocks cache as blocks

theorem checked (q : DrawIndex) : checkMarked lowerNeg90 q = true :=
  marked_of_cache lowerNeg90 cache cache_eq (by_blocks _ blocks) q

end MMSFormal.MomentTwelve.Band.LowerNeg90
