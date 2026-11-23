import MMSFormal.Part05StartingInterval.PolynomialBounds.OneMarkEightScore
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightSampling
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightShift
import MMSFormal.Part03Sampling.ConditionalMoments

namespace MMSFormal.OneMark
open Finset MomentEight TwoMark.Archive MMS.Sampling MMS37.Population

variable {α : Type*} [DecidableEq α] {S : Finset α} {y : α → ℝ} {H : ℝ}

/-- Integrating the symmetric two-draw kernel of a polynomial gives its exact
expectation under uniform sampling without replacement from the centered residual. -/
theorem expect_polyKernel (L : DrawLaw S y H) (s : ℕ) (cs : List ℤ) (d : ℝ)
    (hcard : 8 ≤ S.card) (hs : s ≤ S.card) (degree : cs.length ≤ 9)
    (centered : ∑ i ∈ S, y i = 0) :
    L.expect (polyKernel S.card s cs d H) =
      average S s (fun T => value cs (d + ∑ i ∈ T, y i)) := by
  let term (e : List ℕ × ℚ) := (e.2:ℝ) • drawKernel e.1 H
  let kernel (l : ℕ) := ((shapeTerms S.card s l).map term).sum
  have eval_terms (terms : List (List ℕ × ℚ)) (z w : ℝ) :
      (terms.map term).sum z w = (terms.map (fun e => (e.2:ℝ) * drawKernel e.1 H z w)).sum := by
    induction terms with
    | nil => rfl
    | cons e es ih => simpa only [List.map_cons,List.sum_cons,Pi.add_apply,term,Pi.smul_apply,
        smul_eq_mul] using congrArg ((e.2:ℝ) * drawKernel e.1 H z w + ·) ih
  have expand : polyKernel S.card s cs d H = ∑ l ∈ range cs.length, shiftCoeff cs d l • kernel l := by
    funext z w
    simp only [polyKernel,sum_apply,Pi.smul_apply,smul_eq_mul,kernel,eval_terms]
  rw [expand,map_sum,average_shift S s (fun T => ∑ i ∈ T, y i)]
  apply sum_congr rfl
  intro l hl
  have h8 : l ≤ 8 := by have := mem_range.mp hl; omega
  rw [map_smul,smul_eq_mul,sampleMoment S y s l h8 hcard hs centered]
  congr 1
  simp only [kernel,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨ha,es⟩ := shape_valid h8 he
  change L.expect ((e.2:ℝ) • drawKernel e.1 H) = _
  rw [map_smul,smul_eq_mul,L.kernel_shape _ ha (es.le.trans h8)]

/-- A global indicator minorant bounds a physical branch probability, including
a zero sample sum and a residual of zero energy. -/
theorem expect_polyKernel_le_branch (L : DrawLaw S y H) (s : ℕ) (cs : List ℤ) (d scale : ℝ)
    (hcard : 8 ≤ S.card) (hs : s ≤ S.card) (degree : cs.length ≤ 9)
    (centered : ∑ i ∈ S, y i = 0)
    (minorant : ∀ x, value cs x ≤ scale * (if 0 ≤ x then 1 else 0)) :
    L.expect (polyKernel S.card s cs d H) ≤ scale * branchProb S s y d := by
  rw [expect_polyKernel L s cs d hcard hs degree centered,branchProb_eq_average,←average_mul]
  exact average_mono (fun T _ => minorant (d + ∑ i ∈ T, y i))

end MMSFormal.OneMark
