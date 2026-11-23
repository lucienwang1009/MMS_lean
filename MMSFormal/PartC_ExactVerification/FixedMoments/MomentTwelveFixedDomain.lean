import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPopulation
import MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkDomain

namespace MMSFormal.MomentTwelve.Fixed
open Finset Archive MMS.Sampling OneMark
open private maximumFrame from MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkDomain

def MarkedBox (r : FixedRow) (a b : ℚ) (M D : ℝ) : Prop :=
  if 0 ≤ a then (a:ℝ) ≤ M ∧ M ≤ b ∧ D ≤ -(r.lo:ℝ)
  else (a:ℝ) ≤ -D ∧ -D ≤ b ∧ M ≤ r.hi

private def supports (r : FixedRow) : Bool := decide (13 ≤ r.n ∧ r.k < r.n ∧
  0 < r.scale ∧ r.omitted.length ≤ 13 ∧ r.selected.length ≤ 13) &&
  match r.mark with
  | none => true
  | some (a,b) =>
    if 0 ≤ a then decide (b*r.n/((r.n-1:ℕ):ℚ) ≤ r.hi)
    else decide (b ≤ 0 ∧ r.lo ≤ a*r.n/((r.n-1:ℕ):ℚ))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem archiveSupports : fixedRows.all supports = true := by decide +kernel

theorem parameters (r : FixedRow) (hr : r ∈ fixedRows) :
    13 ≤ r.n ∧ r.k < r.n ∧ 0 < r.scale ∧ r.omitted.length ≤ 13 ∧ r.selected.length ≤ 13 := by
  have h := List.all_eq_true.mp archiveSupports r hr
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem marked_frame {α : Type*} [DecidableEq α] (r : FixedRow) (hr : r ∈ fixedRows) {a b : ℚ}
    (which : r.mark = some (a,b)) (P : TwoMark.Population α r.n r.k) (box : MarkedBox r a b P.M P.D) :
    ∃ (x : ℝ) (f : ResidualFrame α r.n r.k x P.F), (a:ℝ) ≤ x ∧ x ≤ b ∧
      ∀ j ∈ f.s, (r.lo:ℝ) ≤ f.y j ∧ f.y j ≤ r.hi := by
  have h := List.all_eq_true.mp archiveSupports r hr
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,which] at h
  obtain ⟨⟨nn,_,_,_,_⟩,h⟩ := h
  have dn : 0 < ((r.n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r.n-1 by omega)
  have factor (x : ℝ) : x+x/((r.n-1:ℕ):ℝ)=x*r.n/((r.n-1:ℕ):ℝ) := by
    have nval : ((r.n-1:ℕ):ℝ) = (r.n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    field_simp
    rw [nval]
    ring
  by_cases pos : 0 ≤ a
  · simp only [pos,if_true,MarkedBox,decide_eq_true_eq] at box h
    obtain ⟨f,raw⟩ := maximumFrame P
    refine ⟨P.M,f,box.1,box.2.1,?_⟩
    have upper : (b:ℝ)*r.n/((r.n-1:ℕ):ℝ) ≤ r.hi := by exact_mod_cast h
    have shift : 0 ≤ P.M/((r.n-1:ℕ):ℝ) := div_nonneg ((by exact_mod_cast pos : (0:ℝ) ≤ a).trans box.1) dn.le
    intro j hj
    obtain ⟨low,high⟩ := raw j hj
    rw [factor] at high
    exact ⟨by linarith [box.2.2],high.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right box.2.1 (Nat.cast_nonneg _)) dn.le).trans upper)⟩
  · simp only [pos,if_false,MarkedBox,decide_eq_true_eq] at box h
    obtain ⟨f,raw⟩ := minimumFrame P
    refine ⟨-P.D,f,box.1,box.2.1,?_⟩
    have lower : (r.lo:ℝ) ≤ (a:ℝ)*r.n/((r.n-1:ℕ):ℝ) := by exact_mod_cast h.2
    have shift : (-P.D)/((r.n-1:ℕ):ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (box.2.1.trans (by exact_mod_cast h.1)) dn.le
    intro j hj
    obtain ⟨low,high⟩ := raw j hj
    rw [factor] at low
    exact ⟨(lower.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right box.1 (Nat.cast_nonneg _)) dn.le)).trans low, by linarith [box.2.2]⟩

end MMSFormal.MomentTwelve.Fixed
