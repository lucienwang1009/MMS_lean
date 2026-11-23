import MMSFormal.Part03Sampling.FiniteSampling

namespace MMSFormal.OneMark.Continuous
open Finset

private theorem scaled_falling (N a d : ℕ) (hp : 0 < N) (ha : a ≤ N)
    (hd : a+d ≤ N+1) :
    (((N-a).descFactorial d : ℕ) : ℝ) = (N:ℝ)^d *
      ∏ i ∈ range d, (1-((i+a:ℕ):ℝ)*(1/(N:ℝ))) := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,ih (by omega),prod_range_succ,pow_succ]
    have hd' : d ≤ N-a := by omega
    rw [Nat.cast_sub hd',Nat.cast_sub ha,Nat.cast_add]
    field_simp
    ring

/-- Cancel the common factorial and clear the scaled falling factorial
denominator of the probability that a sample contains j specified labels.
The last numerator factor may vanish when k = j = 8 and the mark is selected. -/
theorem choose_ratio_clear (n k j : ℕ) (b : Bool) (hn : 9 ≤ n) (hk : 8 ≤ k)
    (_hkn : k < n) (hj : j ≤ 8) :
    (((if b then k-1 else k).choose j : ℝ) / ((n-1).choose j : ℝ)) *
      (∏ i ∈ range j, (1 - ((i+1:ℕ):ℝ)*((k:ℝ)/n)*(1/(k:ℝ)))) =
    ((k:ℝ)/n)^j * ∏ i ∈ range j, (1 - ((i+(if b then 1 else 0):ℕ):ℝ)*(1/(k:ℝ))) := by
  let a : ℕ := if b then 1 else 0
  have ha : a ≤ 1 := by cases b <;> decide
  have sz : (if b then k-1 else k) = k-a := by cases b <;> simp [a]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hc : (((n-1).choose j:ℕ):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show j ≤ n-1 by omega)).ne'
  have t (i : ℕ) : ((i+1:ℕ):ℝ)*((k:ℝ)/n)*(1/(k:ℝ)) = ((i+1:ℕ):ℝ)*(1/(n:ℝ)) := by
    field_simp
  simp_rw [t]
  rw [sz]
  change _ = ((k:ℝ)/n)^j * ∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*(1/(k:ℝ)))
  have upper := scaled_falling k a j (by omega) (by omega) (by omega)
  have lower := scaled_falling n 1 j (by omega) (by omega) (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at upper lower
  generalize (∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*(1/(k:ℝ)))) = X at upper ⊢
  generalize (∏ i ∈ range j, (1-((i+1:ℕ):ℝ)*(1/(n:ℝ)))) = Y at lower ⊢
  rw [div_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hc (pow_ne_zero j hnR)]
  linear_combination ((n-1).choose j:ℝ) * upper - ((k-a).choose j:ℝ) * lower

end MMSFormal.OneMark.Continuous
