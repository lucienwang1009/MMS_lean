import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.LowerCentral
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.MiddleCentral
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.ComplementMiddle
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.ComplementLower1
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.ComplementLower2
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows.ComplementLower3
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRecover

namespace MMSFormal.MomentTwelve.Band
open Archive

theorem zero_certified (r : BandRow) (hr : r ∈ bandRows) (hm : r.mark = none)
    {p u : ℝ} (hp : (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi) (hu : 0 ≤ u ∧ u ≤ r.uHi)
    (z : Fin 4 → ℝ) (hz : ∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi) :
    0 ≤ zeroPart r.omitted (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u (fun s => sym s z) := by
  have member : r ∈ bandRows.filter (fun t => t.mark.isNone) := List.mem_filter.mpr ⟨hr,by simp [hm]⟩
  rw [show bandRows.filter (fun t => t.mark.isNone) =
    [lowerCentral,middleCentral,complementMiddle,complementLower1,complementLower2,complementLower3] from rfl] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_on_box _ (by decide) hp hu z hz LowerCentral.checked
  · exact zero_on_box _ (by decide) hp hu z hz MiddleCentral.checked
  · exact zero_on_box _ (by decide) hp hu z hz ComplementMiddle.checked
  · exact zero_on_box _ (by decide) hp hu z hz ComplementLower1.checked
  · exact zero_on_box _ (by decide) hp hu z hz ComplementLower2.checked
  · exact zero_on_box _ (by decide) hp hu z hz ComplementLower3.checked

end MMSFormal.MomentTwelve.Band
