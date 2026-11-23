import MMSFormal.SmallRank.FixedPairs.FixedCoordinateCover
import MMSFormal.Part05StartingInterval.RegionalEstimates
import MMSFormal.Part04LargeEntries.NegativeOmission
import MMSFormal.SmallRank.FixedPairs.Spectral.FixedComplement

namespace MMSFormal.Regional
open Finset MMS.Sampling MomentTwelve.Archive
open CoordinateCover (oneBox fixedNegative)
variable {α : Type*} [DecidableEq α]

private theorem fixed_sizes : Spectral.fixedCases.all (fun r =>
    decide (r.mark = 8/5 ∧ r.n < 5*r.k)) = true := by decide +kernel

theorem fixed_with_cases {n k : ℕ} (P : TwoMark.Population α n k) (size : (n,k) ∈ Assembly.fixedPairs) (low : k ≤ 7)
    (positive : ∀ r ∈ Spectral.fixedCases, r.n = n → r.k = k →
      (r.mark:ℝ) ≤ P.M → (k:ℝ)/n ≤ P.F)
    (record : ∀ t ∈ fixedRows, t.n = n → t.k = k →
      (oneBox t.mark t.lo t.hi).contains P.M P.D → (k:ℝ)/n ≤ P.F)
    (two : ∀ t ∈ TwoMark.Inventory.fixedStairs, t.scope = .fixed n k →
      t.contains P.M P.D → (k:ℝ)/n ≤ P.F) :
    (k:ℝ)/n ≤ P.F := by
  have index : (n,k) ∈ Assembly.fixedPairs.filter (fun w => decide (w.2 ≤ 7)) :=
    List.mem_filter.mpr ⟨size,decide_eq_true low⟩
  rw [←Spectral.fixedCases_sizes] at index
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp index
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have info := of_decide_eq_true (List.all_eq_true.mp fixed_sizes r hr)
  by_cases largeM : (r.mark:ℝ) ≤ P.M
  · exact positive r hr rfl rfl largeM
  have hM := le_of_not_ge largeM
  rw [info.1] at hM
  by_cases largeD : (fixedNegative r.n r.k:ℝ) ≤ P.D
  · by_cases band : 2*r.n ≤ 9*r.k
    · apply OneMark.negative_lower P _ (by simpa [fixedNegative,band] using largeD)
      have hn : (0:ℝ) < r.n := by exact_mod_cast (show 0 < r.n by have := P.four; omega)
      apply (le_div_iff₀ hn).mpr
      linarith only [show 2*(r.n:ℝ) ≤ 9*r.k by exact_mod_cast band]
    · exact OneMark.negative_strip P info.2.le (by simpa [fixedNegative,band] using largeD)
  have hD := le_of_not_ge largeD
  have b := extrema P
  have dom : (CoordinateCover.fixedFrame r.n r.k).contains P.M P.D := by
    simpa only [CoordinateCover.fixedFrame,CoordinateCover.Rect.contains,Rat.cast_zero] using
      (show 0 ≤ P.M ∧ P.M ≤ ((8/5:ℚ):ℝ) ∧ 0 ≤ P.D ∧ P.D ≤ (fixedNegative r.n r.k:ℝ)
        from ⟨b.1,hM,b.2,hD⟩)
  rcases CoordinateCover.fixed_cover size low dom with ⟨t,ht,en,ek,hit⟩ | ⟨t,ht,scope,hit⟩
  · exact record t ht en ek hit
  · exact two t ht scope hit

end MMSFormal.Regional
