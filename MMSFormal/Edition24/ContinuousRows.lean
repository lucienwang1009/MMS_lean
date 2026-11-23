import MMSFormal.BandAssembly
import MMSFormal.Certificates.BandTwelveRows.LowerPos85
import MMSFormal.Certificates.BandTwelveRows.LowerPos95
import MMSFormal.Certificates.BandTwelveRows.LowerPos105
import MMSFormal.Certificates.BandTwelveRows.LowerPos115
import MMSFormal.Certificates.BandTwelveRows.LowerPos125
import MMSFormal.Certificates.BandTwelveRows.LowerPos135
import MMSFormal.Certificates.BandTwelveRows.LowerPos145
import MMSFormal.Certificates.BandTwelveRows.LowerPos150
import MMSFormal.Certificates.BandTwelveRows.LowerPos155
import MMSFormal.Certificates.BandTwelveRows.LowerNeg90
import MMSFormal.Certificates.BandTwelveRows.LowerNeg100
import MMSFormal.Certificates.BandTwelveRows.LowerNeg110
import MMSFormal.Certificates.BandTwelveRows.LowerNeg120
import MMSFormal.Certificates.BandTwelveRows.LowerNeg130
import MMSFormal.Certificates.BandTwelveRows.LowerNeg140
import MMSFormal.Certificates.BandTwelveMarkedRecover
import MMSFormal.Certificates.ContinuousOneMarkMiddle1
import MMSFormal.Certificates.ContinuousOneMarkMiddle2
import MMSFormal.Certificates.ContinuousOneMarkUpperA1
import MMSFormal.Certificates.ContinuousOneMarkUpperA2
import MMSFormal.Certificates.ContinuousOneMarkUpperB1
import MMSFormal.Certificates.ContinuousOneMarkUpperB2
import MMSFormal.Certificates.ContinuousOneMarkPopulation
import MMSFormal.Certificates.ContinuousOneMarkRegion
import MMSFormal.NegativeExit

namespace MMSFormal.Edition24
open Finset CoordinateCover MomentTwelve.Archive

private def lowerFrame : LowerBand.Slab → Rect
  | .first => ⟨0,3/4,0,3/2⟩
  | .second => ⟨3/4,1,0,3/2⟩
  | .third => ⟨1,5/4,0,59/40⟩
  | .fourth => ⟨5/4,3/2,0,13/10⟩
  | .fifth => ⟨3/2,8/5,0,6/5⟩

private theorem tile (j : LowerBand.Slab) :
    verify (lowerRows.map (fun r => oneBox r.mark r.lo r.hi)) (lowerFrame j) 32 = true := by
  cases j <;> decide +kernel

open MomentTwelve.Band in
private theorem marked16 (r : BandRow) (hr : r ∈ lowerRows) {a b : ℚ} (hm : r.mark = some (a,b))
    {p u y : ℝ} (dom : DensityBox r p u) (hy : (a:ℝ) ≤ y ∧ y ≤ b)
    (z : Fin 4 → ℝ) (hz : ∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi) :
    0 ≤ markPart (polys r) (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u y (fun s => sym s z) := by
  simp only [lowerRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases hm
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos85.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos95.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos105.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos115.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos125.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos135.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos145.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos150.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerPos155.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg90.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg100.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg110.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg120.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg130.checked
  · exact mark_on_box _ (by intro x; cases x <;> decide) hm ⟨dom.1,dom.2.1⟩ dom.2.2 hy z hz LowerNeg140.checked

open private zero_scores lower_data bandList from MMSFormal.BandAssembly in
open MomentTwelve.Band in
theorem lower16 {α : Type*} [DecidableEq α] {n k : ℕ} (P : LowerBand.Population α n k)
    (j : LowerBand.Slab) (hM : j.containsM P.M) (hD : P.D ≤ j.edges.2.2) (cap : P.D ≤ 3/2) :
    (k:ℝ)/n ≤ P.F := by
  have d₀ : 0 ≤ P.D := (Regional.extrema P.toTwoMark).2
  have point : (lowerFrame j).contains P.M P.D := by
    cases j <;> norm_num [lowerFrame,Rect.contains,LowerBand.Slab.containsM,LowerBand.Slab.edges] at *
      <;> exact ⟨hM.1,hM.2,d₀,by linarith⟩
  obtain ⟨_,box,coord⟩ := verify_sound _ _ _ (tile j) point
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp box
  obtain ⟨lo,hi,uh,multi⟩ := of_decide_eq_true (List.all_eq_true.mp lower_data r hr)
  have k₀ : (0:ℝ) < k := by exact_mod_cast (show 0<k by have := P.rank; omega)
  have dom : DensityBox r ((k:ℝ)/n) (1/(k:ℝ)) := by
    rw [DensityBox,lo,hi,uh]
    push_cast
    exact ⟨P.sampling_bounds.1.1,P.sampling_bounds.1.2,by positivity,
      (div_le_div_iff₀ k₀ (by norm_num)).mpr (by exact_mod_cast (show 1*11 ≤ 1*k by have := P.rank; omega))⟩
  have h := population_at zero_scores r (by rw [bandList]; exact List.mem_append_left _ hr)
    (marked16 r hr) P.toTwoMark (by have := P.rank; omega) dom coord
  simpa [multi] using h

namespace Octic
open OneMark.Continuous

private theorem passed (a : Row × Split) (ha : a ∈ plans) : checkRow a.1 a.2 = true := by
  have table : plans.all (fun e => checkRow e.1 e.2) = true := by
    simp only [plans,List.all_cons,List.all_nil,Bool.and_self,
      mid1_pass,mid2_pass,mid3_pass,mid4_pass,mid5_pass,
      upperA1_pass,upperA2_pass,upperA3_pass,upperA4_pass,upperA5_pass,
      upperB1_pass,upperB2_pass,upperB3_pass,upperB4_pass,upperB5_pass]
  exact List.all_eq_true.mp table a ha

/-- Each covered population belongs to one of the fifteen certified octic rows. -/
theorem probability {α : Type*} [DecidableEq α] {n k : ℕ} (P : TwoMark.Population α n k)
    (covered : CoveredAt n k P.M P.D) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨r,hr,app,dom⟩ := covered
  have membership := hr
  rw [←plan_rows] at hr
  obtain ⟨⟨r,t⟩,hm,rfl⟩ := List.mem_map.mp hr
  exact probability_of_box r membership P app dom (checked_nonneg r membership t (passed (r,t) hm))

end Octic
end MMSFormal.Edition24
