import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkChoose

namespace MMSFormal.MomentTwelve.Band
open Finset
open private scaled_falling from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkChoose

private theorem scaled_all (N a j : ℕ) (hN : 0 < N) (ha : a ≤ N) :
    (((N-a).descFactorial j:ℕ):ℝ) =
      (N:ℝ)^j * ∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*(1/(N:ℝ))) := by
  by_cases h : a+j ≤ N+1
  · exact scaled_falling N a j hN ha h
  have hj : N-a < j := by omega
  have prod0 : (∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*(1/(N:ℝ)))) = 0 := by
    apply prod_eq_zero (mem_range.mpr hj)
    rw [Nat.sub_add_cancel ha]
    have hne : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring
  rw [prod0,Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero,mul_zero]

/-- Clear a slice inclusion probability when deleting a population label and/or
a sample label. The sample falling factorial may vanish at the lowest ranks. -/
theorem choose_ratio (n k a b j : ℕ) (hn : 0<n) (hk : 0<k)
    (ha : a≤n) (hb : b≤k) (hj : j≤n-a) :
    (((k-b).choose j:ℝ)/((n-a).choose j:ℝ)) *
       (∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*((k:ℝ)/n)*(1/(k:ℝ)))) =
    ((k:ℝ)/n)^j * ∏ i ∈ range j, (1-((i+b:ℕ):ℝ)*(1/(k:ℝ))) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hc : ((n-a).choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hm (i : ℕ) : ((i+a:ℕ):ℝ)*((k:ℝ)/n)*(1/(k:ℝ)) = ((i+a:ℕ):ℝ)*(1/(n:ℝ)) := by field_simp
  simp_rw [hm]
  have upper := scaled_all k b j hk hb
  have lower := scaled_all n a j hn ha
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at upper lower
  generalize (∏ i ∈ range j, (1-((i+b:ℕ):ℝ)*(1/(k:ℝ)))) = X at upper ⊢
  generalize (∏ i ∈ range j, (1-((i+a:ℕ):ℝ)*(1/(n:ℝ)))) = Y at lower ⊢
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff hc (pow_ne_zero j hn')]
  linear_combination ((n-a).choose j:ℝ)*upper - ((k-b).choose j:ℝ)*lower

end MMSFormal.MomentTwelve.Band
