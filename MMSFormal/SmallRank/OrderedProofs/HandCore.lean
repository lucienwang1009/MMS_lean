import MMSFormal.SmallRank.OrderedProofs.HandCounting
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner

namespace MMSFormal.Hand
open Finset MMS MMS.Sampling MMS37.Population
open private no_mark from MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner

/-- The complement of the star witness in the sorted population at (24,5). -/
def starCap : List (Fin 24) := [0,20,21,22,23]
def core : Finset (Fin 24) := univ \ starCap.toFinset

theorem core_count (x : Fin 24 → ℝ) (ht : 0 ≤ ∑ i, x i) (hloss : ¬ Wins x starCap) :
    1926 ≤ (good core 5 x).card := by
  have hc : core.card = 19 := by decide
  have ht' : 0 ≤ ∑ i ∈ core, x i := by
    have h := sum_sdiff (f := x) (subset_univ starCap.toFinset)
    rw [List.sum_toFinset _ (show starCap.Nodup by decide)] at h
    change (∑ i ∈ core, x i) + _ = _ at h
    exact le_of_lt (by linarith only [ht,h,show (starCap.map x).sum < 0 from lt_of_not_ge hloss])
  have hL : (14161/85500:ℝ) ≤ success core 5 x := by
    rw [success_eq_branchProb,branchProb_recenter]
    apply no_mark core (center core x) (by omega) (by decide) (by omega) (center_sum _ _ (by omega))
      (by positivity) (by norm_num) (by norm_num) <;> rw [hc] <;>
      norm_num [fourthCoeff,varianceCoeff]
  rw [success,hc] at hL
  have hb : (Nat.choose 19 5 : ℝ) = 11628 := by exact_mod_cast (show Nat.choose 19 5 = 11628 by decide)
  rw [hb] at hL
  by_contra! h
  have z : ((good core 5 x).card : ℝ) ≤ 1925 := by exact_mod_cast (show (good core 5 x).card ≤ 1925 by omega)
  linarith

end MMSFormal.Hand
