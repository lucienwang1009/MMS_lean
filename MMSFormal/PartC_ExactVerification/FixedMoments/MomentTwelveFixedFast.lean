import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedCache
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTrie

namespace MMSFormal.MomentTwelve.Fixed
open Archive OneMark.Continuous.Linear
open OneMark.Continuous (scaledWeight)
open private cached compact cache_eq compact_correct UnitCache.test from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedCache

noncomputable def fastPass (r : FixedRow) : Bool := (List.finRange 13).all fun i =>
  let es := fastUnit r i
  es.map Prod.fst == unitKeys && UnitCache.test cached (es.map fun e => scaledWeight e.2 (commonDen es))

set_option maxHeartbeats 1000000
attribute [local irreducible] cached fastUnit

theorem fastPass_sound (r : FixedRow) (hr : r ∈ fixedRows) (ok : fastPass r = true) : ScoreBound r := by
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  intro i z hz
  choose t ht hzt using fun j => Bernstein.mix_interval (hz j)
  unfold fastPass at ok
  have check := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [Bool.and_eq_true,beq_iff_eq,cache_eq,compact_correct] at check
  have good := check.2
  unfold unitPrep at good
  rw [←check.1] at good
  have test : testBox (fun _ => 0) (fun _ => 1) (fastUnit r i) = true := by
    simpa only [testBox,List.map_map,Function.comp_def] using good
  have positive := testBox_sound _ _ _ test t (fun j => by simpa using ht j)
  rw [fast_unit_value,unitRow_value] at positive
  convert positive using 1
  congr 2
  funext j
  simpa [mul_comm] using (hzt j).symm

end MMSFormal.MomentTwelve.Fixed
