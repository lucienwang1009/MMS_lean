import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveCheckBase
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveCheckTen
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveCheckEleven
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveCheckTwelve

import Mathlib.Tactic.IntervalCases

namespace MMSFormal.MomentTwelve
open Finset MMS.Sampling

theorem sampleMoment {α : Type*} [DecidableEq α] (A : Finset α) (x : α → ℝ) (s d : ℕ)
    (hd : d ≤ 12) (hA : 12 ≤ A.card) (hs : s ≤ A.card) (h0 : ∑ i ∈ A, x i = 0) :
    average A s (fun T => (∑ i ∈ T, x i)^d) =
      ((shapeTerms A.card s d).map (fun e => (e.2:ℝ) * (e.1.map (powerSum x A)).prod)).sum := by
  apply sampleMoment_of_checked A x s d _ (hd.trans hA) hs h0
  interval_cases d
  · exact correct_0
  · exact correct_1
  · exact correct_2
  · exact correct_3
  · exact correct_4
  · exact correct_5
  · exact correct_6
  · exact correct_7
  · exact correct_8
  · exact correct_9
  · exact correct_10
  · exact correct_11
  · exact correct_12

end MMSFormal.MomentTwelve
