import MMSFormal.PartC_ExactVerification.FixedPairs.SelectedRows
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativePositive
import MMSFormal.PartC_ExactVerification.Covers.CoordinateCover
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPopulation

namespace MMSFormal.Edition24.FixedEight
open Finset CoordinateCover MomentTwelve.Archive

/-- Every one of the 25 selected records needs its score on its full domain.
The two unmarked records use their own scores as well. -/
def Scores := ∀ r ∈ rows, MomentTwelve.Fixed.ScoreBound r

def frame (j : Fin 8) : Rect := ⟨0,(fixedSpectralRow j).mark,0,13/10⟩

private def tiles (n k : ℕ) : List Rect :=
  ((rows.filter (fun r => r.n == n && r.k == k)).map fun r => oneBox r.mark r.lo r.hi) ++
    (if (n,k) = (37,8) then [⟨0,1/2,0,11/10⟩] else [])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem cover_test (j : Fin 8) :
    verify (tiles (fixedSpectralRow j).n (fixedSpectralRow j).k) (frame j) 32 = true := by
  fin_cases j <;> decide +kernel

theorem cover (j : Fin 8) {M D : ℝ} (dom : (frame j).contains M D) :
    (∃ r ∈ rows, r.n=(fixedSpectralRow j).n ∧ r.k=(fixedSpectralRow j).k ∧
      (oneBox r.mark r.lo r.hi).contains M D) ∨
    ((fixedSpectralRow j).n=37 ∧ (fixedSpectralRow j).k=8 ∧ M ≤ 1/2 ∧ D ≤ 11/10) := by
  obtain ⟨a,ha,hit⟩ := verify_sound _ _ _ (cover_test j) dom
  rcases List.mem_append.mp ha with row | extra
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
    obtain ⟨inRows,hn,hk⟩ := (show r∈rows ∧ r.n=(fixedSpectralRow j).n ∧ r.k=(fixedSpectralRow j).k by
      simpa only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] using mem)
    exact Or.inl ⟨r,inRows,hn,hk,hit⟩
  · split at extra
    · rename_i pair
      obtain ⟨hn,hk⟩ := Prod.mk.inj pair
      obtain rfl := List.mem_singleton.mp extra
      norm_num [Rect.contains] at hit
      exact Or.inr ⟨hn,hk,hit.2.1,hit.2.2.2⟩
    · contradiction

end MMSFormal.Edition24.FixedEight
