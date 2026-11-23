import MMSFormal.Part05StartingInterval.Continuous.BandPopulation
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveCertifiedZero
import MMSFormal.Part04LargeEntries.ComplementBounds
import MMSFormal.Part05StartingInterval.RegionalEstimates
import MMSFormal.Part05StartingInterval.StartingPairs
import MMSFormal.Part05StartingInterval.LowerSlabs
import MMSFormal.Part05StartingInterval.Continuous.SamplingBounds

namespace MMSFormal.Regional
open Finset MMS.Sampling MomentTwelve.Archive
open MomentTwelve.Band (ZeroScores DensityBox zero_probability zero_population zero_certified)

variable {α : Type*} [DecidableEq α] {n k : ℕ}

private theorem bandList : bandRows = lowerRows ++
    [middleCentral,complementMiddle,complementLower1,complementLower2,complementLower3] := rfl

private theorem zero_scores : ZeroScores where
  zero := by
    intro r hr hm p u dom z hz
    exact zero_certified r hr hm ⟨dom.1,dom.2.1⟩ dom.2.2 z hz

theorem continuous_complement (P : TwoMark.Population α n k) (hk : 9 ≤ k)
    (hn : n < 5*k) : Spectral.ComplementBound P (Spectral.continuousTarget n k P.M) := by
  by_cases upper : Spectral.densityOdds n k ≤ 4/15 ∨ 39/20 ≤ P.M
  · simpa [Spectral.continuousTarget,upper] using basic_complement P hn.le
  have range := Spectral.density_range P.rank P.four hn
  intro S hs hc ht
  have four := P.four
  have m0 : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have k0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have qEq : Spectral.densityOdds n k = (k:ℝ)/S.card := by
    rw [Spectral.densityOdds,hc,Nat.cast_sub (by omega : k ≤ n)]
  have u : 1/(k:ℝ) ≤ 1/9 := (div_le_div_iff₀ k0 (by norm_num)).mpr (by exact_mod_cast (show 1*9 ≤ 1*k by omega))
  have bound (c : Complement.Box) (hc' : c ∈ Complement.boxes) (hr : c.row ∈ bandRows)
      (hzero : c.row.mark = none) (hu : (1:ℝ)/9 ≤ c.row.uHi)
      (pbox : (c.row.pLo:ℝ) ≤ Spectral.densityOdds n k ∧ Spectral.densityOdds n k ≤ c.row.pHi)
      (tbox : 1/(S.card:ℝ) ≤ c.tHi) :
      (c.row.multiplier:ℝ)*Spectral.densityOdds n k ≤ success S k P.x := by
    rw [qEq] at pbox ⊢
    apply Complement.box_probability c hc' _ _ (by omega) (by omega) (by omega) pbox tbox _ ht.le
    intro y hz hv dom
    rw [mul_comm]
    exact zero_probability zero_scores _ hr hzero S y (by omega) (by omega) (by omega)
      ⟨pbox.1,pbox.2,by positivity,u.trans hu⟩ hz hv dom
  simp only [Spectral.continuousTarget,if_neg upper]
  have lower' : 4/15 ≤ Spectral.densityOdds n k := le_of_not_ge (not_or.mp upper).1
  by_cases mid : Spectral.densityOdds n k ≤ 2/7
  · rw [if_pos mid]
    have m32 : 32 ≤ S.card := by
      have v := (div_le_iff₀ m0).mp (qEq ▸ mid)
      have k₉ : (9:ℝ) ≤ k := by exact_mod_cast hk
      by_contra! small
      have m31 : (S.card:ℝ) ≤ 31 := by exact_mod_cast (show S.card ≤ 31 by omega)
      linarith
    have t : 1/(S.card:ℝ) ≤ 1/32 := (div_le_div_iff₀ m0 (by norm_num)).mpr
      (by exact_mod_cast (show 1*32 ≤ 1*S.card by omega))
    have b := bound ⟨complementMiddle,1/32⟩ (by simp [Complement.boxes])
      (by rw [bandList]; simp) rfl (by norm_num [complementMiddle])
      (by norm_num [complementMiddle]; exact ⟨lower',mid⟩)
      (by simpa using t)
    simpa [complementMiddle] using b
  rw [if_neg mid]
  have q₂ : 2/7 ≤ Spectral.densityOdds n k := le_of_not_ge mid
  have m27 : 27 ≤ S.card := by omega
  have t : 1/(S.card:ℝ) ≤ 1/27 := (div_le_div_iff₀ m0 (by norm_num)).mpr
    (by exact_mod_cast (show 1*27 ≤ 1*S.card by omega))
  rcases le_total (Spectral.densityOdds n k) (3/10) with a | a
  · have b := bound ⟨complementLower1,1/27⟩ (by simp [Complement.boxes])
      (by rw [bandList]; simp) rfl (by norm_num [complementLower1])
      (by norm_num [complementLower1]; exact ⟨q₂,a⟩) (by simpa using t)
    simpa [complementLower1] using b
  rcases le_total (Spectral.densityOdds n k) (8/25) with b | b
  · have c := bound ⟨complementLower2,1/27⟩ (by simp [Complement.boxes])
      (by rw [bandList]; simp) rfl (by norm_num [complementLower2])
      (by norm_num [complementLower2]; exact ⟨a,b⟩) (by simpa using t)
    simpa [complementLower2] using c
  · have c := bound ⟨complementLower3,1/27⟩ (by simp [Complement.boxes])
      (by rw [bandList]; simp) rfl (by norm_num [complementLower3])
      (by norm_num [complementLower3]; exact ⟨b,range.2⟩) (by simpa using t)
    simpa [complementLower3] using c

theorem middle_central (P : TwoMark.Population α n k)
    (band : Assembly.MiddleBand n k) (hm : P.M ≤ 19/20) (hd : P.D ≤ 11/10) : (k:ℝ)/n ≤ P.F := by
  have hp := (TwoMark.Middle.sampling_bounds band.1 band.2.1 band.2.2.le).1
  have h₀ := extrema P
  have hk := band.1
  have k₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have u : (1:ℝ)/k ≤ 1/9 := (div_le_div_iff₀ k₀ (by norm_num)).mpr
    (by exact_mod_cast (show 1*9 ≤ 1*k by omega))
  have a := zero_population zero_scores middleCentral (by rw [bandList]; simp) rfl P (by omega)
    (by simpa only [DensityBox,middleCentral,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (show 4/19 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 2/9 ∧ 0 ≤ 1/(k:ℝ) ∧ 1/(k:ℝ) ≤ 1/9 from ⟨hp.1,hp.2,by positivity,u⟩))
    (by norm_num [middleCentral,CoordinateCover.oneBox,CoordinateCover.Rect.contains]; exact ⟨h₀.1,hm,h₀.2,hd⟩)
  simpa [middleCentral] using a

private theorem lower_data : lowerRows.all (fun r => decide
    (r.pLo = 2/9 ∧ r.pHi = 1/4 ∧ r.uHi = 1/11 ∧ r.multiplier = 1)) = true := by decide +kernel

end MMSFormal.Regional
