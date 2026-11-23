import MMSFormal.Part03Sampling.Conditioning.TwoMarkPopulation

namespace MMSFormal.LowerBand
open Finset MMS.Sampling

/-- A real population in the lower starting strip. -/
structure Population (α : Type*) [DecidableEq α] (n k : ℕ) where
  s : Finset α
  x : α → ℝ
  size : s.card = n
  nonempty : s.Nonempty
  centered : ∑ i ∈ s, x i = 0
  unitVariance : varianceCoeff s.card k * (∑ i ∈ s, x i ^ 2) = 1
  rank : 11 ≤ k
  four : 4*k < n
  density : 2*n ≤ 9*k

variable {α : Type*} [DecidableEq α] {n k : ℕ}

noncomputable def Population.M (P : Population α n k) : ℝ := P.s.sup' P.nonempty P.x
noncomputable def Population.D (P : Population α n k) : ℝ := -(P.s.inf' P.nonempty P.x)
noncomputable def Population.F (P : Population α n k) : ℝ := success P.s k P.x

def Population.toTwoMark (P : Population α n k) : MMSFormal.TwoMark.Population α n k :=
  ⟨P.s, P.x, P.size, P.nonempty, P.centered, P.unitVariance, (by have := P.rank; omega), P.four⟩

theorem Population.M_nonneg (P : Population α n k) : 0 ≤ P.M := by
  by_contra! h
  have hn : ∀ i ∈ P.s, P.x i < 0 :=
    fun i hi => lt_of_le_of_lt (le_sup' P.x hi) h
  have hs := sum_neg hn P.nonempty
  linarith [P.centered]

/-- A single enclosing (p,t) box for the entire physical lower strip. -/
theorem Population.sampling_bounds (P : Population α n k) :
    (2/9 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 1/4) ∧ (0 ≤ (1:ℝ)/n ∧ (1:ℝ)/n ≤ 1/45) := by
  have hk := P.rank
  have hn := P.four
  have hn' : (45:ℝ) ≤ n := by exact_mod_cast (show 45 ≤ n by omega)
  have hpos : (0:ℝ) < n := by linarith
  have h9 : 2*(n:ℝ) ≤ 9*k := by exact_mod_cast P.density
  have h4 : 4*(k:ℝ) ≤ n := by exact_mod_cast hn.le
  exact ⟨⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩,
    ⟨by positivity, (div_le_div_iff₀ hpos (by norm_num)).mpr (by linarith)⟩⟩

/-- Convert the sampling probability of an actual population to an index count. -/
theorem Population.count_of_probability (P : Population α n k) (h : (k:ℝ)/n ≤ P.F) :
    (n-1).choose (k-1) ≤ (MMS.good P.s k P.x).card :=
  P.toTwoMark.count_of_probability h

end MMSFormal.LowerBand
