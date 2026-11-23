import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation
import MMSFormal.Part05StartingInterval.PolynomialBounds.OneMarkEightExpectation

namespace MMSFormal.OneMark
open Finset TwoMark.Archive MMS.Sampling MMS37.Population

/-- A one-mark certificate transfers a two-draw score bound to the actual win
probability. The same centered residual is used for the omitted and selected
branches, with sample sizes k and k-1 respectively. -/
theorem frame_bound {α : Type*} [DecidableEq α] {n k : ℕ} {mark F : ℝ}
    (f : ResidualFrame α n k mark F) (polys : Bool → List ℤ)
    {scale target lo hi : ℝ} (scale_pos : 0 < scale) (hn : 9 ≤ n) (hk : k < n)
    (degree : ∀ b, (polys b).length ≤ 9)
    (minorant : ∀ b x, value (polys b) x ≤ scale * (if 0 ≤ x then 1 else 0))
    (support : ∀ i ∈ f.s, lo ≤ f.y i ∧ f.y i ≤ hi)
    (score : ∀ z w, (lo ≤ z ∧ z ≤ hi) → (lo ≤ w ∧ w ≤ hi) →
      target * scale ≤
        (1-(k:ℝ)/n) * polyKernel (n-1) k (polys false) (mean n k mark false) (energy n k mark) z w +
        ((k:ℝ)/n) * polyKernel (n-1) (k-1) (polys true) (mean n k mark true) (energy n k mark) z w) :
    target ≤ F := by
  have card_eq := f.card_eq
  have hcard : 8 ≤ f.s.card := by omega
  let L := drawLaw f.s f.y (card_pos.mp (by omega)) f.norm_eq
  let p := (k:ℝ)/n
  let K := fun (b : Bool) => polyKernel (n-1) (if b then k-1 else k) (polys b)
    (mean n k mark b) (energy n k mark)
  have bound (b : Bool) :
      L.expect (K b) ≤ scale * branchProb f.s (if b then k-1 else k) f.y (mean n k mark b) := by
    have hsize : (if b then k-1 else k) ≤ f.s.card := by cases b <;> simp <;> omega
    have h := expect_polyKernel_le_branch L _ (polys b) (mean n k mark b) scale hcard hsize
      (degree b) f.centered (minorant b)
    rwa [card_eq] at h
  have low : target * scale ≤ L.expect ((1-p) • K false + p • K true) :=
    L.le_expect (fun i hi j hj => score (f.y i) (f.y j) (support i hi) (support j hj))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at low
  have np : 0 ≤ p := by dsimp [p]; positivity
  have nq : 0 ≤ 1-p := by
    apply sub_nonneg.mpr
    exact (div_le_one (by exact_mod_cast (show 0 < n by omega))).2 (by exact_mod_cast hk.le)
  have ub := add_le_add (mul_le_mul_of_nonneg_left (bound false) nq)
    (mul_le_mul_of_nonneg_left (bound true) np)
  apply (mul_le_mul_iff_of_pos_right scale_pos).mp
  calc
    target * scale ≤ _ := low.trans ub
    _ = ((1-p) * branchProb f.s k f.y (mean n k mark false) +
        p * branchProb f.s (k-1) f.y (mean n k mark true)) * scale := by dsimp; ring
    _ = F * scale := congrArg (· * scale) f.success_eq.symm

end MMSFormal.OneMark
