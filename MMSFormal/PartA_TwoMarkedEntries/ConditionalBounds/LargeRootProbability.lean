import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootSlice

namespace MMSFormal.Certificates.LargeRoot
open Finset MMS.Sampling MMS37.Population MMS37.Branch
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

theorem Witness.leading_nonpos {w : Witness} (h : w.valid) : w.quartic.c4 ≤ 0 := by
  cases w with
  | zero => exact le_refl _
  | contact a b =>
    obtain ⟨ha,hb⟩ := h
    exact contact_lead (by positivity) (by positivity)
  | square a b => exact neg_nonpos.mpr (sq_nonneg _)

/-- Centered moments shared by every minorant on one physical sampling branch. -/
theorem ResidualFrame.slice_moments (f : ResidualFrame α n k M D F)
    (hk : 2 ≤ k) (hn : 4*k < n) (j : Marks) (H η ξ : ℝ)
    (hnorm : powerSum f.y f.s 2 = H) (h3 : powerSum f.y f.s 3 = H*η)
    (h4 : powerSum f.y f.s 4 = H*ξ) :
    let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
    let l := k-j.count
    let Y := fun t : Finset α => ∑ i ∈ t, f.y i
    l ≤ f.s.card ∧ 0 ≤ u.varianceFactor ∧ average f.s l Y = 0 ∧
      average f.s l (fun t => Y t^2) = u.varianceFactor*H ∧
      average f.s l (fun t => Y t^3) = u.skewFactor*(u.varianceFactor*H)*η ∧
      average f.s l (fun t => Y t^4) =
        3*u.h*u.varianceFactor*H^2 + u.varianceFactor*H*(u.rho*ξ) := by
  dsimp only
  let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
  let l := k-j.count
  let Y := fun t : Finset α => ∑ i ∈ t, f.y i
  obtain ⟨_,hv,hf,hg⟩ := branchParameters_physical n k (by omega) (by omega) M D j
  have hc := f.card_eq
  rw [← hc] at hv hf hg
  change u.varianceFactor=varianceCoeff f.s.card l at hv
  change u.h=fourthCoeff f.s.card l at hf
  change u.skewFactor=((f.s.card:ℝ)-2*l)/((f.s.card:ℝ)-2) at hg
  have hl : l ≤ f.s.card := by dsimp [l]; omega
  have h3c : 4 ≤ f.s.card := by omega
  have e1 : average f.s l Y = 0 := first_moment f.y f.s l (by omega) hl f.centered
  have e2 : average f.s l (fun t => Y t^2) = u.varianceFactor*H := by
    rw [← hnorm,hv]; exact second_moment f.y f.s l (by omega) hl f.centered
  have e3 : average f.s l (fun t => Y t^3) = u.skewFactor*(u.varianceFactor*H)*η := by
    dsimp [Y]
    rw [third_moment f.y f.s l (by omega) hl f.centered,← hv,← hg,h3]
    ring
  have ev : 0 ≤ u.varianceFactor := by
    have hle : (l:ℝ) ≤ f.s.card := by exact_mod_cast hl
    have hcard : (4:ℝ) ≤ f.s.card := by exact_mod_cast h3c
    rw [hv,varianceCoeff]
    apply div_nonneg (mul_nonneg (by positivity) (by linarith))
    exact mul_nonneg (by positivity) (by linarith)
  refine ⟨hl,ev,e1,e2,e3,?_⟩
  rw [fourth_moment f.y f.s l h3c hl f.centered, ← hv, ← hf, h4, hnorm]
  dsimp only [BranchParameters.rho]; ring

end
end MMSFormal.Certificates.LargeRoot
