import MMSFormal.PartC_ExactVerification.TwoMark.SupportPolynomial
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.SupportProbability

namespace MMSFormal.Certificates.LowerFour
open LargeRoot MMS37.Branch
noncomputable section

/-- Mass times the moment lower bound of one quartic at either endpoint. -/
private def term (cap : ℝ) (q : Quartic) (u : BranchParameters) (H e : ℝ) :=
  let w := u.varianceFactor*H
  u.mass*q.bound u.mean w (u.skewFactor*w*e)
    (3*u.h*u.varianceFactor*H^2+w*(cap*e^2))

private theorem core_scaled (q : Quartic) (P V T B C A s r N cap d E Y m : ℝ)
    (hP : P ≠ 0) (hV : V ≠ 0) (hT : T ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hA : A ≠ 0) :
    core P V T C (B*C) s r N cap d E Y m (Four.ofQuartic q) =
      (A*P^2*V^4*T*(B*C)) *
      term cap q ⟨d/V,m/A,s*r/(V*T),N/(B*C),(r-s)/B,cap⟩ (E/(P*V)) (Y/V) := by
  dsimp [core,term,Four.ofQuartic,Quartic.bound,Quartic.val]
  field_simp [hP,hV,hT,hB,hC,hA]
  ring

theorem scale_pos {p t : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : t < 1/5) :
    0 < scoreScale p t := by
  have a : 0 < 1-t := by linarith
  have b : 0 < 1-p := by linarith
  have v : 0 < 1-2*t := by linarith
  have t' : 0 < 1-2*t-t := by linarith
  have b' : 0 < 1-2*t-2*t := by linarith
  have c' : 0 < 1-2*t-3*t := by linarith
  unfold scoreScale
  positivity

private theorem branch_scaled (caps : Marks → ℚ) (p t M D Y : ℝ) (j : Marks) (q : Quartic)
    (hp : 0 < p) (hp' : p < 1) (ht : t < 1/5) :
    weightedTerm p t M D Y (caps j:ℝ) j (Four.ofQuartic q) =
    scoreScale p t * term (caps j:ℝ) q (branchParameters p t M D j) (energy p t M D) (Y/(1-2*t)) := by
  let P := p*(1-p)
  let V := 1-2*t
  have hP : P ≠ 0 := mul_ne_zero hp.ne' (by linarith)
  have hV : V ≠ 0 := by dsimp [V]; linarith
  have hT : V-t ≠ 0 := by dsimp [V]; linarith
  have hB : V-2*t ≠ 0 := by dsimp [V]; linarith
  have hC : V-3*t ≠ 0 := by dsimp [V]; linarith
  have hA : 1-t ≠ 0 := by linarith
  rw [energy_eq_div _ _ _ _ hP hV]
  have mean (x y : ℝ) : x+y/V = (x*V+y)/V := by field_simp
  cases j <;>
    dsimp only [weightedTerm,branchParameters,denEnergy,scoreScale] <;>
    push_cast <;>
    change _ = _ * term _ q (BranchParameters.mk (_ + _/V) _ _ _ _ _) _ _ <;>
    rw [mean] <;>
    exact core_scaled q P V (V-t) (V-2*t) (V-3*t) (1-t) _ _ _ _ _ _ _ _
      hP hV hT hB hC hA

theorem endpoint_scaled (caps : Marks → ℚ) (p t M D : ℝ) (row : WitnessRow) (upper : Bool)
    (hp : 0 < p) (hp' : p < 1) (ht : t < 1/5) :
    Marks.total (fun j => weightedTerm p t M D (endpointNum upper t M D)
      (caps j:ℝ) j (Four.ofQuartic (row.get j).quartic)) - p*scoreScale p t =
    scoreScale p t * (endpointScore (fun j => (row.get j).quartic) (fun j => (caps j:ℝ)) p t M D
      (if upper then supportA t M D else -supportB t M D) - p) := by
  have hV : 1-2*t ≠ 0 := by linarith
  have Y : endpointNum upper t M D/(1-2*t) =
      (if upper then supportA t M D else -supportB t M D) := by
    cases upper <;> dsimp [endpointNum,supportA,supportB] <;> field_simp <;> ring
  simp only [fun j => branch_scaled caps p t M D (endpointNum upper t M D) j
      (row.get j).quartic hp hp' ht, Y, Marks.total,endpointScore,weightedQuartic,term]
  ring

end
end MMSFormal.Certificates.LowerFour
