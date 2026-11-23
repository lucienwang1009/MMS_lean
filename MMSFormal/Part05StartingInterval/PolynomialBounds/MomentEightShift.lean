import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightScore

namespace MMSFormal.TwoMark.Archive
open Finset MMS.Sampling

private theorem value_powers (cs : List ℤ) (x : ℝ) :
    value cs x = ∑ r ∈ range cs.length, ((cs.getD r 0 : ℤ):ℝ)*x^r := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    change (c:ℝ)+x*value cs x = _
    rw [ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)

private theorem shifted_power (a y : ℝ) (r N : ℕ) (hr : r < N) :
    (a+y)^r = ∑ l ∈ range N, if l ≤ r then (r.choose l:ℝ)*a^(r-l)*y^l else 0 := by
  rw [add_comm a y,add_pow]
  apply sum_subset_zero_on_sdiff (range_mono (show r+1 ≤ N by omega))
  · intro l hl
    obtain ⟨_,hl⟩ := mem_sdiff.mp hl
    rw [mem_range] at hl
    simp [show ¬ l ≤ r by omega]
  · intro l hl
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hl))]
    ring

private theorem value_shift (cs : List ℤ) (a y : ℝ) :
    value cs (a+y) = ∑ l ∈ range cs.length, shiftCoeff cs a l*y^l := by
  rw [value_powers]
  calc
    _ = ∑ r ∈ range cs.length, ∑ l ∈ range cs.length,
        (if l ≤ r then ((cs.getD r 0:ℤ):ℝ)*r.choose l*a^(r-l) else 0)*y^l := by
      apply sum_congr rfl; intro r hr
      rw [shifted_power a y r cs.length (mem_range.mp hr),mul_sum]
      apply sum_congr rfl; intro l _
      split_ifs <;> ring
    _ = _ := by rw [sum_comm]; simp only [shiftCoeff,sum_mul]

/-- Expand the archived Horner polynomial at a shifted sample and average
each coefficient against its corresponding centered sample moment. -/
theorem average_shift {ι : Type*} (s : Finset ι) (l : ℕ) (Y : Finset ι → ℝ) (cs : List ℤ) (a : ℝ) :
    average s l (fun T => value cs (a+Y T)) =
      ∑ d ∈ range cs.length, shiftCoeff cs a d * average s l (fun T => (Y T)^d) := by
  simp only [average,value_shift]
  rw [sum_comm, sum_div]
  apply sum_congr rfl; intro d _
  rw [← mul_sum, mul_div_assoc]

end MMSFormal.TwoMark.Archive
