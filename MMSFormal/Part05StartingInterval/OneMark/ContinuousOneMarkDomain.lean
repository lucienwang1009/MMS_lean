import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkData
import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation

namespace MMSFormal.OneMark.Continuous
open Finset

def supportOK (r : Row) : Bool :=
  decide (0 ≤ r.pHi ∧ 0 ≤ r.uHi ∧ r.pHi*r.uHi < 1 ∧
    if r.positive then 0 ≤ r.lo ∧ r.bgLo = -r.other ∧ 0 ≤ r.bgHi ∧
        r.bgHi*(1-r.pHi*r.uHi) = r.hi
    else r.hi ≤ 0 ∧ r.bgHi = r.other ∧ r.bgLo ≤ 0 ∧
        r.bgLo*(1-r.pHi*r.uHi) = r.lo)

private theorem supportChecks : rows.all supportOK = true := by decide +kernel

variable {α : Type*} [DecidableEq α] {n k : ℕ}

private theorem maximumFrame (P : TwoMark.Population α n k) :
    ∃ f : ResidualFrame α n k P.M P.F, ∀ i ∈ f.s,
      -P.D + P.M/((n-1 : ℕ):ℝ) ≤ f.y i ∧
      f.y i ≤ P.M + P.M/((n-1 : ℕ):ℝ) := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup' P.nonempty P.x
  change P.M = P.x a at he
  have h := oneMarkFrame P a ha
  rw [← he] at h
  exact h

/-- The original opposite-extremum cap suffices after centering the remaining
coordinates. The factor 1/(1-1/n) accounts for the deleted extremum. -/
theorem physicalFrame_of_support (r : Row) (check : supportOK r = true) (P : TwoMark.Population α n k)
    (app : r.applies n k) (box : r.contains P.M P.D) :
    ∃ f : ResidualFrame α n k (r.mark P.M P.D) P.F,
      ∀ i ∈ f.s, (r.bgLo:ℝ) ≤ f.y i ∧ f.y i ≤ r.bgHi := by
  simp only [supportOK,decide_eq_true_eq] at check
  obtain ⟨ph,uh,vmax,ends⟩ := check
  obtain ⟨_,pHi,uHi⟩ := app
  have rank := P.rank
  have strip := P.four
  have n1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have n0 : (0:ℝ) < n := by linarith
  have k0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have vpos : 0 < 1 - 1/(n:ℝ) := sub_pos.mpr ((div_lt_one n0).mpr n1)
  have uv : (k:ℝ)/n * (1/(k:ℝ)) = 1/(n:ℝ) := by field_simp
  have pHr : 0 ≤ (r.pHi:ℝ) := by exact_mod_cast ph
  have small : 1/(n:ℝ) ≤ (r.pHi:ℝ)*r.uHi := by
    rw [←uv]
    exact mul_le_mul pHi uHi (by positivity) pHr
  have posm : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have scaled (x : ℝ) : x + x / ((n-1:ℕ):ℝ) = x / (1-1/(n:ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    field_simp [ne_of_gt (sub_pos.mpr n1),n0.ne',vpos.ne']
    ring
  cases which : r.positive with
  | false =>
    simp only [which,Bool.false_eq_true,if_false] at ends
    obtain ⟨sgn,eqhi,lo₀,eqlo⟩ := ends
    have sgn' : (r.hi:ℝ) ≤ 0 := by exact_mod_cast sgn
    have eqhi' : (r.bgHi:ℝ) = r.other := by exact_mod_cast eqhi
    have lo₀' : (r.bgLo:ℝ) ≤ 0 := by exact_mod_cast lo₀
    have eqlo' : (r.bgLo:ℝ)*(1-(r.pHi:ℝ)*r.uHi) = r.lo := by exact_mod_cast eqlo
    simp only [Row.contains,Row.mark,which,Bool.false_eq_true,if_false] at box
    obtain ⟨hlo,hhi,hcap⟩ := box
    obtain ⟨f,support⟩ := minimumFrame P
    rw [show r.mark P.M P.D = -P.D by simp [Row.mark,which]]
    refine ⟨f,fun i hi => ?_⟩
    obtain ⟨lower,upper⟩ := support i hi
    rw [scaled] at lower
    have hlow : (r.bgLo:ℝ) ≤ -P.D / (1-1/(n:ℝ)) := by
      apply (le_div_iff₀ vpos).mpr
      calc
        _ ≤ (r.bgLo:ℝ)*(1-(r.pHi:ℝ)*r.uHi) := mul_le_mul_of_nonpos_left (by linarith) lo₀'
        _ = _ := eqlo'
        _ ≤ _ := hlo
    have shift := div_nonpos_of_nonpos_of_nonneg (hhi.trans sgn') posm.le
    exact ⟨hlow.trans lower, upper.trans ((add_le_of_nonpos_right shift).trans (eqhi' ▸ hcap))⟩
  | true =>
    simp only [which,if_true] at ends
    obtain ⟨sgn,eqlo,hi₀,eqhi⟩ := ends
    have sgn' : 0 ≤ (r.lo:ℝ) := by exact_mod_cast sgn
    have eqlo' : (r.bgLo:ℝ) = -(r.other:ℝ) := by exact_mod_cast eqlo
    have hi₀' : 0 ≤ (r.bgHi:ℝ) := by exact_mod_cast hi₀
    have eqhi' : (r.bgHi:ℝ)*(1-(r.pHi:ℝ)*r.uHi) = r.hi := by exact_mod_cast eqhi
    simp only [Row.contains,Row.mark,which,if_true] at box
    obtain ⟨hlo,hhi,hcap⟩ := box
    obtain ⟨f,support⟩ := maximumFrame P
    rw [show r.mark P.M P.D = P.M by simp [Row.mark,which]]
    refine ⟨f,fun i hi => ?_⟩
    obtain ⟨lower,upper⟩ := support i hi
    rw [scaled] at upper
    have hupp : P.M / (1-1/(n:ℝ)) ≤ (r.bgHi:ℝ) := by
      apply (div_le_iff₀ vpos).mpr
      calc
        _ ≤ (r.hi:ℝ) := hhi
        _ = _ := eqhi'.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hi₀'
    have shift := div_nonneg (sgn'.trans hlo) posm.le
    rw [eqlo']
    exact ⟨(neg_le_neg hcap).trans ((le_add_of_nonneg_right shift).trans lower),upper.trans hupp⟩

theorem physicalFrame (r : Row) (hr : r ∈ rows) (P : TwoMark.Population α n k)
    (app : r.applies n k) (box : r.contains P.M P.D) :
    ∃ f : ResidualFrame α n k (r.mark P.M P.D) P.F,
      ∀ i ∈ f.s, (r.bgLo:ℝ) ≤ f.y i ∧ f.y i ≤ r.bgHi :=
  physicalFrame_of_support r (List.all_eq_true.mp supportChecks r hr) P app box

end MMSFormal.OneMark.Continuous
