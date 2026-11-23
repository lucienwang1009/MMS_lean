import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignArithmetic
import Mathlib.Topology.Algebra.Ring.Real

namespace MMSFormal.Certificates.SignPolynomial

/-- Along a radial path every compiled expression is continuous. -/
private theorem Expr.radial (a : Expr) (x v z d : ℝ) :
    Continuous (fun r : ℝ => a.val (r*x) (r*v) (r*z) (r*d)) := by
  induction a with
  | const => exact continuous_const
  | var i => fin_cases i <;> exact continuous_id.mul continuous_const
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | neg _ ha => exact ha.neg
  | pow _ k ha => exact ha.pow k

private theorem orthant_preimage {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s/(1+s) = x := by
  have h : 0 < 1-x := sub_pos.mpr hx.2
  let s := x/(1-x)
  have hs : 0 ≤ s := div_nonneg hx.1 h.le
  refine ⟨s, hs, (div_eq_iff (show 1+s ≠ 0 by linarith)).2 ?_⟩
  dsimp [s]
  field_simp
  ring

/-- The compiled numerator has nonnegative coefficients, and its four
coordinate denominators are positive throughout the orthant. -/
theorem expr_nonnegative_orthant (a : Expr) (h : ops.pos a.compile.n = true)
    (x v z d : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    0 ≤ a.val (x/(1+x)) (v/(1+v)) (z/(1+z)) (d/(1+d)) := by
  rw [← compile_eval hx hv hz hd]
  apply div_nonneg ((sound hx hv hz hd).pos _ h)
  dsimp only [Deg.val]
  positivity

/-- Extend the four nonnegative-orthant inequalities to all upper faces of the
unit cube at once, including intersections of degenerate chart faces. -/
theorem expr_nonnegative_cube (a : Expr) (h : ops.pos a.compile.n = true)
    {x v z d : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) : 0 ≤ a.val x v z d := by
  have pre {r u : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (hu : 0 ≤ u ∧ u ≤ 1) :
      ∃ s : ℝ, 0 ≤ s ∧ s/(1+s) = r*u :=
    orthant_preimage ⟨mul_nonneg hr.1 hu.1,(mul_le_of_le_one_right hr.1 hu.2).trans_lt hr.2⟩
  let g := fun r : ℝ => a.val (r*x) (r*v) (r*z) (r*d)
  have hclose : (1:ℝ) ∈ closure (Set.Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have hh : 0 ≤ g 1 := by
    apply ContinuousWithinAt.closure_le (f := fun _ : ℝ => (0:ℝ)) hclose
      continuousWithinAt_const (a.radial x v z d).continuousWithinAt
    intro r hr
    obtain ⟨i, hi, ei⟩ := pre hr hx
    obtain ⟨j, hj, ej⟩ := pre hr hv
    obtain ⟨k, hk, ek⟩ := pre hr hz
    obtain ⟨l, hl, el⟩ := pre hr hd
    simpa only [ei,ej,ek,el] using expr_nonnegative_orthant a h i j k l hi hj hk hl
  simpa [g] using hh

end MMSFormal.Certificates.SignPolynomial
