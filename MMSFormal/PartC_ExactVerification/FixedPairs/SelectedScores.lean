import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch48
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch49
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch50
import MMSFormal.Part05StartingInterval.FixedPairs.EightPairCover
import MMSFormal.PartC_ExactVerification.FixedMoments.FixedZero.High
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch51
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch52
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch53
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch54
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch56
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch57
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch58
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch59
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch60
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch61
import MMSFormal.PartC_ExactVerification.FixedMoments.Twelve.Batch62
  
namespace MMSFormal.Edition24.FixedEight
open MomentTwelve.Archive MomentTwelve.Fixed

/-- Close the 25 selected probability bounds using exactly their individual
score theorems. The two unmarked cases use their own cube checks. -/
theorem scores : Scores := by
  intro r hr
  have mem := archival hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  · exact score_f37k9r0 mem
  · exact score_f37k9r1 mem
  · exact score_f37k9r4 mem
  · exact zeroPass_sound _ mem rfl zero_f38k9r0
  · exact score_f38k9r1 mem
  · exact score_f38k9r3 mem
  · exact zeroPass_sound _ mem rfl zero_f40k9r0
  · exact score_f40k9r1 mem
  · exact score_f40k9r3 mem
  · exact score_f41k10r0 mem
  · exact score_f41k10r1 mem
  · exact score_f41k10r5 mem
  · exact score_f43k10r0 mem
  · exact score_f43k10r1 mem
  · exact score_f43k10r2 mem
  · exact score_f43k10r4 mem
  · exact score_f33k8r0 mem
  · exact fastPass_sound f33k8r1 mem pass_f33k8r1
  · exact fastPass_sound f33k8r4 mem pass_f33k8r4
  · exact fastPass_sound f35k8r0 mem pass_f35k8r0
  · exact fastPass_sound f35k8r1 mem pass_f35k8r1
  · exact fastPass_sound f35k8r2 mem pass_f35k8r2
  · exact fastPass_sound f35k8r4 mem pass_f35k8r4
  · exact score_f37k8r1 mem
  · exact score_f37k8r4 mem

end MMSFormal.Edition24.FixedEight
