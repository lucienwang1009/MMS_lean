import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MMSFormal.Certificates.LargeRoot

/-- Closed physical domain of this rectangle. -/
structure InRoot (p t M D : ℝ) : Prop where
  p_lo : 2/9 ≤ p
  p_hi : p ≤ 1/4
  t_lo : 0 ≤ t
  rank_floor : 11*t ≤ p
  four_floor : 4*p+t ≤ 1
  M_lo : 3/2 ≤ M
  M_hi : M ≤ 8/5
  D_lo : 6/5 ≤ D
  D_hi : D ≤ 46/25

/-- The physical sampling parameters of a lower-half finite population satisfy the root constraints. -/
theorem inRoot_of_ranks {n k : ℕ} {M D : ℝ} (hk : 11 ≤ k)
    (hn : 4*k+1 ≤ n) (hdensity : 2*n ≤ 9*k)
    (hM : 3/2 ≤ M ∧ M ≤ 8/5) (hD : 6/5 ≤ D ∧ D ≤ 46/25) :
    InRoot ((k : ℝ)/n) (1/(n : ℝ)) M D := by
  have hfour : 4*(k : ℝ)+1 ≤ n := by exact_mod_cast hn
  have hlow : 2*(n : ℝ) ≤ 9*k := by exact_mod_cast hdensity
  have hrank : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < n := by linarith
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith),
    (div_le_iff₀ hpos).mpr (by linarith), by positivity, ?_, ?_, hM.1, hM.2, hD.1, hD.2⟩
  · calc 11*(1/(n : ℝ)) = 11/n := by ring
         _ ≤ (k : ℝ)/n := div_le_div_of_nonneg_right hrank hpos.le
  · calc 4*((k : ℝ)/n)+1/n = (4*k+1)/n := by ring
         _ ≤ 1 := (div_le_one hpos).mpr hfour

/-- Parametrization of any closed interval, including singleton intervals. -/
theorem exists_unit_parameter {lo hi x : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ x = lo + z*(hi-lo) := by
  rcases (hl.trans hu).eq_or_lt with heq | hlt
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hpos : 0 < hi-lo := sub_pos.mpr hlt
    refine ⟨(x-lo)/(hi-lo), div_nonneg (sub_nonneg.mpr hl) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    ring

end MMSFormal.Certificates.LargeRoot
