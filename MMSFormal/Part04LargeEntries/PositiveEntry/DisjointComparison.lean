import MMSFormal.Part04LargeEntries.PositiveEntry.Endpoints

namespace MMSFormal.Spectral
open Finset MMS.Sampling
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- A statement only about genuine positive-total complements of the
original population. Used for both the polynomial and analytic bounds. -/
def ComplementBound (P : TwoMark.Population α n k) (K : ℝ) : Prop :=
  ∀ C ⊆ P.s, C.card=n-k → 0 < ∑ j ∈ C,P.x j → K ≤ success C k P.x

def StrictComplementBound (P : TwoMark.Population α n k) (K : ℝ) : Prop :=
  ∀ C ⊆ P.s, C.card=n-k → 0 < ∑ j ∈ C,P.x j → K < success C k P.x

theorem strict_complement_lower (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s)
    {K : ℝ} (lb : StrictComplementBound P K) (ha : 0<mean (firstLoss P i)) :
    K < joint (firstLoss P i) (secondWin P i)/mean (firstLoss P i) := by
  classical
  let D := (P.s.powersetCard (n-k)).filter (fun C => 0 < ∑ j ∈ C,P.x j)
  have memD {C} : C ∈ D ↔ (C⊆P.s ∧ C.card=n-k) ∧ 0 < ∑ j ∈ C,P.x j := by
    simp [D,mem_powersetCard]
  by_cases ne : D.Nonempty
  · obtain ⟨C,hC,small⟩ := D.exists_min_image (fun C => success C k P.x) ne
    obtain ⟨⟨hc,hsize⟩,ht⟩ := memD.mp hC
    exact (lb C hc hsize ht).trans_le (complement_lower P hi
      (fun Z hz hzc hzt => small Z (memD.mpr ⟨⟨hz,hzc⟩,hzt⟩)) ha)
  · exact (lt_add_one K).trans_le (complement_lower P hi
      (fun C hc hsize ht => (ne ⟨C,memD.mpr ⟨⟨hc,hsize⟩,ht⟩⟩).elim) ha)

theorem population_upper (P : TwoMark.Population α n k) {i : α} (hi : i∈P.s)
    (h : P.F < (k:ℝ)/n) (hn : n < 5*k) (R S B : ℝ)
    (hR : eigenvalue (n-1) (k-1) k 1 ≤ R) (hS : eigenvalue (n-1) (k-1) k 2 ≤ S)
    (hRS : 2*S≤R) (hB : 1≤B) (h1 : 3*fourthCoeff (n-1) k ≤ B*varianceCoeff (n-1) k)
    (h2 : 1-3*fourthCoeff (n-1) k ≤ B*varianceCoeff (n-1) k) :
    let q := densityOdds n k
    let a := mean (firstLoss P i)
    let z := q*a
    joint (firstLoss P i) (secondWin P i)/a ≤ z+Real.sqrt (q*(1-a)*shape R S B z) := by
  let U := residual P i
  have card : U.card=n-1 := residual_card P hi
  have rank := P.rank
  have four := P.four
  have qr := density_range rank four hn
  have ht := counterexample_rates P hi h
  letI := layer_nonempty (U:=U) (s:=k-1) (by omega)
  have ha' : mean (firstLoss P i) ≤ 1 := by
    rw [←mean_const (ι:=Layer U (k-1)) 1]
    apply mean_mono
    intro X
    rcases lossEvent_bool U (k-1) P.x (P.x i) X with h|h <;>
      change lossEvent U (k-1) P.x (P.x i) X ≤ 1 <;> simp [h]
  have hq : 0≤densityOdds n k := by linarith only [qr.1]
  have zz := mul_le_mul_of_nonneg_left ha' hq
  rw [mul_one] at zz
  exact conditional_upper (U:=U) (r:=k-1) (s:=k) (by omega) (by omega)
    (firstLoss P i) (secondWin P i) (lossEvent_bool U (k-1) P.x (P.x i)) (winEvent_bool U k P.x 0)
    _ R S B (card ▸ hR) (card ▸ hS) hRS hB (card ▸ h1) (card ▸ h2)
    ht.1 ht.2.le (by linarith only [zz,qr.2])

end
end MMSFormal.Spectral
