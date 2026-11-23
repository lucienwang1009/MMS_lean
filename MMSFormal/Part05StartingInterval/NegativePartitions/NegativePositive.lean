import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeComplements
import MMSFormal.Part05StartingInterval.FixedPairs.SpectralComparison

namespace MMSFormal.Edition24
open Finset MMS.Sampling Spectral
open private fixedReady FixedCase.R FixedCase.S FixedCase.B FixedCase.q FixedCase.G FixedCase.A
  FixedCase.Z FixedCase.t from MMSFormal.Part05StartingInterval.FixedPairs.SpectralComparison
noncomputable section

/-- The eight rows of the 24-page fixed-size table. Fields are the original
population size, rank, threshold M₀, spectral ceiling U, and complement bound C. -/
def fixedSpectralRow : Fin 8 → FixedCase :=
  ![⟨33,8,90/100,2890/10000,34/115⟩, ⟨35,8,112/100,2288/10000,18886/82225⟩,
    ⟨37,8,95/100,2308/10000,16190/69069⟩, ⟨37,9,90/100,2923/10000,323/1092⟩,
    ⟨38,9,124/100,2271/10000,1292/5655⟩, ⟨40,9,110/100,2271/10000,79981/350610⟩,
    ⟨41,10,90/100,2949/10000,266/899⟩, ⟨43,10,120/100,2272/10000,22977/100688⟩]

set_option maxHeartbeats 2000000 in
private theorem fixed_spectral_checks (j : Fin 8) : fixedReady (fixedSpectralRow j) := by
  fin_cases j <;> norm_num [fixedSpectralRow,fixedReady,FixedCase.Z,FixedCase.t,FixedCase.A,
    FixedCase.B,FixedCase.S,FixedCase.R,FixedCase.G,FixedCase.q,exactOdds,densityOdds,varianceCoeff,
    fourthCoeff,eigenvalue,inclusionRate,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial,Nat.factorial,max_def]

variable {α : Type*} [DecidableEq α]

/-- The sharp boundary estimate and the five deletion arguments provide C on
every positive-total complement used for the spectral upper bound. -/
theorem fixed_complement_bound (j : Fin 8)
    (P : TwoMark.Population α (fixedSpectralRow j).n (fixedSpectralRow j).k) :
    ComplementBound P (fixedSpectralRow j).lower := by
  intro S _ hs ht
  fin_cases j
  · have rate := boundary_population S 8 hs (by decide) (by decide) P.x ht.le
    norm_num [fixedSpectralRow,boundaryRate,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial] at rate ⊢
    exact rate
  · have rate := fixed_complement_population 0 S hs P.x ht.le
    norm_num [fixedSpectralRow,complementRow,ComplementRow.C,ComplementRow.k] at rate ⊢
    exact rate
  · have rate := fixed_complement_population 1 S hs P.x ht.le
    norm_num [fixedSpectralRow,complementRow,ComplementRow.C,ComplementRow.k] at rate ⊢
    exact rate
  · have rate := boundary_population S 9 hs (by decide) (by decide) P.x ht.le
    norm_num [fixedSpectralRow,boundaryRate,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial] at rate ⊢
    exact rate
  · have rate := fixed_complement_population 2 S hs P.x ht.le
    norm_num [fixedSpectralRow,complementRow,ComplementRow.C,ComplementRow.k] at rate ⊢
    exact rate
  · have rate := fixed_complement_population 3 S hs P.x ht.le
    norm_num [fixedSpectralRow,complementRow,ComplementRow.C,ComplementRow.k] at rate ⊢
    exact rate
  · have rate := boundary_population S 10 hs (by decide) (by decide) P.x ht.le
    norm_num [fixedSpectralRow,boundaryRate,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial] at rate ⊢
    exact rate
  · have rate := fixed_complement_population 4 S hs P.x ht.le
    norm_num [fixedSpectralRow,complementRow,ComplementRow.C,ComplementRow.k] at rate ⊢
    exact rate

/-- The high-positive exit for every fixed pair of the 24-page edition. -/
theorem fixed_positive_population (j : Fin 8)
    (P : TwoMark.Population α (fixedSpectralRow j).n (fixedSpectralRow j).k)
    (hm : ((fixedSpectralRow j).mark:ℝ) ≤ P.M) : ((fixedSpectralRow j).k:ℝ)/(fixedSpectralRow j).n ≤ P.F := by
  exact fixed_positive_of_checks (fixedSpectralRow j) (fixed_spectral_checks j) P hm
    (fixed_complement_bound j P)

end
end MMSFormal.Edition24
