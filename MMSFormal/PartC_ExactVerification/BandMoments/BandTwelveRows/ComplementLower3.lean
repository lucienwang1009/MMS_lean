import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveKernel

namespace MMSFormal.MomentTwelve.Band.ComplementLower3
open Archive Bernstein
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def cache : Packed := packed_cache% zeroPack complementLower3
private theorem cache_eq : cache = zeroPack complementLower3 := by decide +kernel
check_draw_blocks cache as blocks

theorem checked (q : DrawIndex) : checkZero complementLower3 q = true :=
  groups_of_cache complementLower3 cache cache_eq (by_blocks _ blocks) q

end MMSFormal.MomentTwelve.Band.ComplementLower3
