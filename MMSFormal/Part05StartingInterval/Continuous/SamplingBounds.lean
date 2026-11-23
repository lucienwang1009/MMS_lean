import MMSFormal.Part05StartingInterval.DensityRanges.PopulationBase

namespace MMSFormal.TwoMark.Middle
variable {n k : ℕ}

/-- The closed sampling box for the middle density strip at rank at least nine. -/
theorem sampling_bounds (hk : 9 ≤ k) (hn : 9*k ≤ 2*n) (hn' : 4*n ≤ 19*k) :
    (4/19 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 2/9) ∧ (0 ≤ (1:ℝ)/n ∧ (1:ℝ)/n ≤ 1/41) := by
  have h41 : (41:ℝ) ≤ n := by exact_mod_cast (show 41 ≤ n by omega)
  have hpos : (0:ℝ) < n := by linarith
  have low : 9*(k:ℝ) ≤ 2*n := by exact_mod_cast hn
  have high : 4*(n:ℝ) ≤ 19*k := by exact_mod_cast hn'
  exact ⟨⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩,
    ⟨by positivity, (div_le_div_iff₀ hpos (by norm_num)).2 (by linarith)⟩⟩

end MMSFormal.TwoMark.Middle

namespace MMSFormal.TwoMark.Upper
variable {n k : ℕ}

/-- Physical sampling parameters in the upper starting strip. -/
theorem sampling_bounds (hk : 8 ≤ k) (hn : 19*k ≤ 4*n) (hn' : n ≤ 5*k) :
    (1/5 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 4/19) ∧ (0 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1/38) := by
  have h38 : (38:ℝ) ≤ n := by exact_mod_cast (show 38 ≤ n by omega)
  have hpos : (0:ℝ) < n := by linarith
  have low : 19*(k:ℝ) ≤ 4*n := by exact_mod_cast hn
  have high : (n:ℝ) ≤ 5*k := by exact_mod_cast hn'
  exact ⟨⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩,
    ⟨by positivity, (div_le_div_iff₀ hpos (by norm_num)).2 (by linarith)⟩⟩

end MMSFormal.TwoMark.Upper
