import MMSFormal.Part05StartingInterval.RegionalEstimates
import MMSFormal.Part04LargeEntries.NegativeOmission
import MMSFormal.PartC_ExactVerification.FixedPairs.SelectedScores
import MMSFormal.PartB_AveragedMoments.Boundary.Cover
import MMSFormal.PartB_AveragedMoments.FixedSizes.FixedOmission
import MMSFormal.PartB_AveragedMoments.TwoResidualDraws37x8
import MMSFormal.PartC_ExactVerification.FixedPairs.ProbabilityFromScore
import MMSFormal.PartC_ExactVerification.FixedPairs.SelectedMinorants

namespace MMSFormal.Edition24.FixedEight
open Finset CoordinateCover MomentTwelve.Archive
private theorem size_facts (j : Fin 8) :
    let r := fixedSpectralRow j
    r.n ≤ 5*r.k ∧ r.mark ≤ 5/4 ∧
    (FixedInteriorSize r.n r.k ∨ (r.n=4*r.k+1 ∧ (r.k=8 ∨ r.k=9 ∨ r.k=10) ∧ r.mark ≤ 9/10)) := by
  fin_cases j <;> norm_num [fixedSpectralRow,FixedInteriorSize]

variable {α : Type*} [DecidableEq α]

private theorem on_boundary {n k : ℕ} (P : TwoMark.Population α n k) (h : n=4*k+1)
    (ranks : k=8 ∨ k=9 ∨ k=10) (hm : P.M ≤ 9/10) (lo : 13/10 ≤ P.D) (hi : P.D ≤ 19/10) :
    (k:ℝ)/n ≤ P.F := by
  subst n
  exact Sextic.Fixed.boundary_small_population P ranks hm lo hi

private theorem on_pair {n k : ℕ} (P : TwoMark.Population α n k) (n37 : n=37) (k8 : k=8)
    (hm : P.M ≤ 1/2) (hd : P.D ≤ 11/10) : (k:ℝ)/n ≤ P.F := by
  subst n k
  exact Pair37.population P hm hd

private theorem selected_bound {n k : ℕ} (P : TwoMark.Population α n k)
    (r : FixedRow) (hr : r ∈ rows) (nEq : r.n=n) (kEq : r.k=k)
    (box : (oneBox r.mark r.lo r.hi).contains P.M P.D)
    (pass : ∀ a ∈ rows, ∀ Q : TwoMark.Population α a.n a.k,
      (oneBox a.mark a.lo a.hi).contains Q.M Q.D → (a.k:ℝ)/a.n ≤ Q.F) : (k:ℝ)/n ≤ P.F := by
  subst n k
  exact pass r hr P box

/-- Cover the full parameter plane for one of the eight fixed populations. The
only polynomial inputs in the remaining compact rectangle are the selected rows. -/
theorem indexed (j : Fin 8) (P : TwoMark.Population α (fixedSpectralRow j).n (fixedSpectralRow j).k)
    (ih : Smaller α (fixedSpectralRow j).n)
    (pass : ∀ a ∈ rows, ∀ Q : TwoMark.Population α a.n a.k,
      (oneBox a.mark a.lo a.hi).contains Q.M Q.D → (a.k:ℝ)/a.n ≤ Q.F) :
    ((fixedSpectralRow j).k:ℝ)/(fixedSpectralRow j).n ≤ P.F := by
  let r := fixedSpectralRow j
  obtain ⟨small,cap,kind⟩ := size_facts j
  by_cases high : (r.mark:ℝ) ≤ P.M
  · exact fixed_positive_population j P high
  have hM := le_of_not_ge high
  by_cases far : 19/10 ≤ P.D
  · exact OneMark.negative_strip P small (by linarith)
  have hD := le_of_not_ge far
  by_cases middle : 13/10 ≤ P.D
  · rcases kind with interior | ⟨edge,ranks,smallMark⟩
    · apply fixed_omission P interior ih _ middle hD
      apply hM.trans
      simpa [r] using (Rat.cast_le (K:=ℝ)).mpr cap
    · apply on_boundary P edge ranks _ middle hD
      apply hM.trans
      simpa [r] using (Rat.cast_le (K:=ℝ)).mpr smallMark
  have pos := Regional.extrema P
  have dom : (frame j).contains P.M P.D := by
    norm_num [frame,Rect.contains]
    exact ⟨pos.1,hM,pos.2,le_of_not_ge middle⟩
  rcases cover j dom with ⟨a,ha,nEq,kEq,box⟩ | ⟨hn,hk,hm,hd⟩
  · exact selected_bound P a ha nEq kEq box pass
  · exact on_pair P hn hk hm hd

variable {n k : ℕ}

/-- At each of the eight original fixed sizes, 25 scores in total suffice
in the smaller-population induction. Both unmarked rows use the supplied score. -/
theorem population (P : TwoMark.Population α n k) (sizes : (n,k) ∈ Sextic.Fixed.sizes)
    (ih : Smaller α n) (scores : Scores) : (k:ℝ)/n ≤ P.F := by
  rw [show Sextic.Fixed.sizes = List.ofFn (fun j : Fin 8 =>
    ((fixedSpectralRow j).n,(fixedSpectralRow j).k)) from rfl] at sizes
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp sizes
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  apply indexed j P ih
  intro r hr Q box
  exact fixed_row_checked r (archival hr) Q box (pointwise hr) (scores r hr)

/-- The fixed-size branch with all 25 selected row scores discharged. -/
theorem certified_population (P : TwoMark.Population α n k) (sizes : (n,k) ∈ Sextic.Fixed.sizes)
    (ih : Smaller α n) : (k:ℝ)/n ≤ P.F := population P sizes ih scores

end MMSFormal.Edition24.FixedEight
