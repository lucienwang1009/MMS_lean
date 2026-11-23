import MMSFormal.Part05StartingInterval.Continuous.MarkedRows
import MMSFormal.PartB_AveragedMoments.UniformBounds.Cover
import MMSFormal.PartB_AveragedMoments.UniformBounds.UniformBoundary
import MMSFormal.PartA_TwoMarkedEntries.UpperRanges.LargePositive

namespace MMSFormal.Edition24
open Finset
variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- Uniform omission between the two D endpoints of the corresponding band. -/
theorem uniform_omission (b : OmitBand) (P : TwoMark.Population α n k) (ih : Smaller α n)
    (rk : b.rank ≤ k) (pl : b.lo ≤ (k:ℝ)/n) (pu : (k:ℝ)/n ≤ b.hi)
    (hM : P.M ≤ 5/4) (lo : b.depth ≤ P.D) (hi : P.D ≤ Sextic.Uniform.upperDepth b) :
    (k:ℝ)/n ≤ P.F := by
  by_cases small : P.M ≤ b.start
  · exact Sextic.Uniform.small_maximum b P rk pl pu small lo hi
  have md : P.M ≤ P.D := by
    have h : 5/4 ≤ b.depth := by cases b <;> norm_num [OmitBand.depth]
    exact hM.trans (h.trans lo)
  by_cases interior : 4*k+2 ≤ n
  · exact uniform_interior b P rk pl pu interior ih (le_of_not_ge small) lo md
  have four := P.four
  have eqn : n = 4*k+1 := by omega
  cases b with
  | lower =>
    have rank : 11 ≤ k := rk
    let Q : LowerBand.Population α n k :=
      ⟨P.s,P.x,P.size,P.nonempty,P.centered,P.unitVariance,rank,four,by omega⟩
    exact uniform_lower_boundary Q eqn ih (le_of_not_ge small) hM lo
  | middle =>
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have h := (div_le_iff₀ n0).mp (show (k:ℝ)/n ≤ 2/9 from pu)
    have nine : 9*k ≤ 2*n := by exact_mod_cast (show 9*(k:ℝ) ≤ 2*n by linarith)
    have nineK : 9 ≤ k := rk
    omega
  | upper =>
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have h := (div_le_iff₀ n0).mp (show (k:ℝ)/n ≤ 4/19 from pu)
    have high : 19*k ≤ 4*n := by exact_mod_cast (show 19*(k:ℝ) ≤ 4*n by linarith)
    have eight : 8 ≤ k := rk
    omega

theorem middle_population (P : TwoMark.Population α n k) (hn : n < 5*k)
    (band : Assembly.MiddleBand n k) (ih : Smaller α n) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨hk,hl,hr⟩ := band
  by_cases largeD : 189/100 ≤ P.D
  · exact OneMark.negative_strip P hn.le largeD
  by_cases largeM : 8/5 ≤ P.M
  · exact Spectral.continuous_positive P hn largeM (Regional.continuous_complement P hk hn)
  have hm := le_of_not_ge largeM
  have hp := (TwoMark.Middle.sampling_bounds hk hl hr.le).1
  by_cases small : P.M ≤ 5/4
  · by_cases omission : 3/2 ≤ P.D
    · exact uniform_omission .middle P ih hk hp.1 hp.2 small omission (by change P.D ≤ 19/10; linarith)
    rcases le_total (11/10) P.D with large | low
    · apply Octic.probability P
      exact OneMark.Continuous.middle_cover hk hp (.inr (.inr (.inr ⟨small,large,by linarith⟩)))
    rcases le_total P.M (19/20) with lowM | highM
    · exact Regional.middle_central P ⟨hk,hl,hr⟩ lowM low
    · exact Octic.probability P (OneMark.Continuous.middle_cover hk hp (.inl ⟨highM,small,low⟩))
  have wide := lt_of_not_ge small
  rcases le_total (31/20) P.D with above | below
  · exact TwoUpper.highD_population P (by omega) hl hn.le ih (by linarith) hm above
  rcases le_total P.M (3/2) with a | b
  · exact Octic.probability P (OneMark.Continuous.middle_cover hk hp (.inr (.inl ⟨wide.le,a,below⟩)))
  rcases le_total P.D (11/10) with l | h
  · exact Octic.probability P (OneMark.Continuous.middle_cover hk hp (.inr (.inr (.inl ⟨b,by linarith,l⟩))))
  exact TwoUpper.largeM_population P (by omega) hl hn.le ih b hm h

theorem upper_population (P : TwoMark.Population α n k) (hn : n < 5*k)
    (band : Assembly.UpperBand n k) (ih : Smaller α n) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨hk,hs⟩ := band
  by_cases largeD : 189/100 ≤ P.D
  · exact OneMark.negative_strip P hn.le largeD
  by_cases largeM : 8/5 ≤ P.M
  · apply Spectral.continuous_positive P hn largeM
    have four := P.four
    have pos : (0:ℝ) < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k<n by omega))
    have hq : Spectral.densityOdds n k ≤ 4/15 := by
      apply (div_le_iff₀ pos).mpr
      linarith only [show 19*(k:ℝ) ≤ 4*n by exact_mod_cast hs]
    simpa [Spectral.continuousTarget,hq] using Regional.basic_complement P hn.le
  have hm := le_of_not_ge largeM
  have hd := le_of_not_ge largeD
  have pos := (Regional.extrema P).1
  have hp := (TwoMark.Upper.sampling_bounds hk hs hn.le).1
  rcases le_total (31/20) P.D with high | low
  · rcases le_total P.M (11/10) with small | big
    · exact uniform_omission .upper P ih hk hp.1 hp.2 (by linarith) high hd
    · exact TwoUpper.highD_population P hk (by omega) hn.le ih big hm high
  have octic (coord : (0 ≤ P.M ∧ P.M ≤ 3/2 ∧ P.D ≤ 31/20) ∨
      (3/2 ≤ P.M ∧ P.M ≤ 17/10 ∧ P.D ≤ 11/10)) : (k:ℝ)/n ≤ P.F := by
    apply Octic.probability P
    rcases le_total ((k:ℝ)/n) (5/24) with a | b
    · exact OneMark.Continuous.upperA_cover hk ⟨hp.1,a⟩ coord
    · apply OneMark.Continuous.upperB_cover hk ⟨b,hp.2⟩
      exact coord.imp id (fun h => ⟨h.1,by linarith only [h.2.1],h.2.2⟩)
  rcases le_total P.M (3/2) with a | b
  · exact octic (.inl ⟨pos,a,low⟩)
  rcases le_total P.D (11/10) with c | d
  · exact octic (.inr ⟨b,by linarith,c⟩)
  exact TwoUpper.largeM_population P hk (by omega) hn.le ih b hm d

end MMSFormal.Edition24
