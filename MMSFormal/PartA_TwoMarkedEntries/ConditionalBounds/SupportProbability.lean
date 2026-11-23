import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootProbability
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootPopulation
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootCaps

namespace MMSFormal.Certificates.LargeRoot

open Finset MMS.Sampling MMS37.Population MMS37.Branch MMSFormal.LowerBand
noncomputable section

def ValidMinorants (q : Marks → Quartic) : Prop :=
  ∀ j, (∀ x, (q j).val x ≤ if 0 ≤ x then 1 else 0) ∧ (q j).c4 ≤ 0

/-- Upper bound for the ratio of fourth to second residual moments from its support. -/
def supportJ (t M D η : ℝ) : ℝ :=
  supportA t M D * supportB t M D + (supportA t M D-supportB t M D)*η

def weightedQuartic (q : Marks → Quartic) (p t M D η : ℝ) (T : Marks → ℝ) : ℝ :=
  let H := energy p t M D
  Marks.total (fun j =>
    let u := branchParameters p t M D j
    let w := u.varianceFactor*H
    u.mass*(q j).bound u.mean w (u.skewFactor*w*η) (3*u.h*u.varianceFactor*H^2+w*T j))

structure MomentData (p t M D F η ξ : ℝ) : Prop where
  energy_nonneg : 0 ≤ energy p t M D
  eta_lo : -supportB t M D ≤ η
  eta_hi : η ≤ supportA t M D
  eta_sq : η^2 ≤ ξ
  xi_le_H : ξ ≤ energy p t M D
  xi_le_J : ξ ≤ supportJ t M D η
  lower : ∀ (q : Marks → Quartic), ValidMinorants q → ∀ T : Marks → ℝ,
    (∀ j, (branchParameters p t M D j).rho*ξ ≤ T j) → weightedQuartic q p t M D η T ≤ F

/-- Extraction from the actual uniform sample. Centering bounds the residuals
between the marked extrema minus their mean, including zero residual energy. -/
theorem population_moment_data {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : MMSFormal.TwoMark.Population α n k) (hsep : 0 < P.M+P.D) :
    ∃ η ξ : ℝ, MomentData ((k:ℝ)/n) (1/(n:ℝ)) P.M P.D P.F η ξ := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let H := energy p t P.M P.D
  let A := supportA t P.M P.D
  let B := supportB t P.M P.D
  have hk := P.rank
  have hn := P.four
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kn : (k:ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  have ppos : 0 ≤ p := div_nonneg (by positivity) npos.le
  have ptop : p+t ≤ 1 := by dsimp [p,t]; rw [← add_div]; exact (div_le_one npos).2 kn
  have pt : t ≤ p := by dsimp [p,t]; exact div_le_div_of_nonneg_right (by linarith) npos.le
  have tpos : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨f,hf⟩ := twoMarkFrame P hsep
  have hc := f.card_eq
  have hne : f.s.Nonempty := card_pos.mp (by omega)
  have hsA : 0 ≤ A := by
    by_contra! h
    have hneg := sum_neg (s := f.s) (fun i hi => lt_of_le_of_lt (hf i hi).2 h) hne
    linarith [f.centered]
  have hsB : 0 ≤ B := by
    by_contra! h
    have hpos' := sum_pos (s := f.s) (fun i hi => lt_of_lt_of_le (neg_pos.mpr h) (hf i hi).1) hne
    linarith [f.centered]
  let η := powerSum f.y f.s 3/H
  let ξ := powerSum f.y f.s 4/H
  obtain ⟨hH,h3,h4',hηl,hηu,hηξ,hξH,hξJ⟩ := residual_parameters f.s f.y A B hf hsA hsB
  rw [f.norm_eq] at hH h3 h4' hηl hηu hηξ hξH hξJ
  refine ⟨η,ξ,hH,hηl,hηu,hηξ,hξH,hξJ,?_⟩
  intro q hq T hT
  rw [f.success_eq]
  have lebranch (j : Marks) :
      let u := branchParameters p t P.M P.D j
      let w := u.varianceFactor*H
      u.mass*(q j).bound u.mean w (u.skewFactor*w*η) (3*u.h*u.varianceFactor*H^2+w*T j) ≤
        u.mass*branchProb f.s (k-j.count) f.y u.mean := by
    let u := branchParameters p t P.M P.D j
    obtain ⟨hl,hv,h₁,h₂,h₃,h₄⟩ := f.slice_moments hk hn j H η ξ f.norm_eq h3 h4'
    have hm : 0 ≤ u.mass := by
      have hp : 0 ≤ p := by linarith
      have hp' : 0 ≤ 1-p := by linarith
      have ht : 0 ≤ 1-t := by linarith
      have hpt : 0 ≤ p-t := by linarith
      have hdt : 0 ≤ 1-p-t := by linarith
      cases j <;> dsimp [u,branchParameters] <;> positivity
    apply mul_le_mul_of_nonneg_left _ hm
    apply quartic_lower f.s (k-j.count) hl _ _ _ _ _ (q j) (hq j).1 (hq j).2 h₁ h₂ h₃
    exact h₄.le.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hT j) (mul_nonneg hv hH)) _)
  exact add_le_add (add_le_add (add_le_add (lebranch .neither) (lebranch .minimumOnly))
    (lebranch .maximumOnly)) (lebranch .both)

variable {p t M D F η ξ : ℝ}

theorem MomentData.support_lower (m : MomentData p t M D F η ξ)
    (q : Marks → Quartic) (hq : ValidMinorants q) (cap : Marks → ℝ)
    (hcap₀ : ∀ j, 0 ≤ cap j) (hcap : ∀ j, (branchParameters p t M D j).rho ≤ cap j) :
    weightedQuartic q p t M D η
      (fun j => cap j * supportJ t M D η) ≤ F := by
  apply m.lower q hq
  intro j
  exact (mul_le_mul_of_nonneg_right (hcap j) ((sq_nonneg η).trans m.eta_sq)).trans
    (mul_le_mul_of_nonneg_left m.xi_le_J (hcap₀ j))

def endpointScore (q : Marks → Quartic) (cap : Marks → ℝ) (p t M D e : ℝ) : ℝ :=
  weightedQuartic q p t M D e (fun j => cap j*e^2)

/-- The support majorant is affine in the skew. At the two support endpoints
its fourth-moment factor J equals the square of the endpoint. -/
theorem MomentData.bound_of_endpoints (m : MomentData p t M D F η ξ)
    (q : Marks → Quartic) (hq : ValidMinorants q) (cap : Marks → ℝ)
    (hcap₀ : ∀ j, 0 ≤ cap j) (hcap : ∀ j, (branchParameters p t M D j).rho ≤ cap j)
    (hlo : p ≤ endpointScore q cap p t M D (-supportB t M D))
    (hhi : p ≤ endpointScore q cap p t M D (supportA t M D)) : p ≤ F := by
  obtain ⟨θ,hθ,hθ',hη⟩ := exists_unit_parameter m.eta_lo m.eta_hi
  apply le_trans _ (m.support_lower q hq cap hcap₀ hcap)
  have affine :
      weightedQuartic q p t M D η (fun j => cap j * supportJ t M D η) =
        (1-θ)*endpointScore q cap p t M D (-supportB t M D) + θ*endpointScore q cap p t M D (supportA t M D) := by
    rw [hη]
    simp only [endpointScore,weightedQuartic,Marks.total,supportJ,Quartic.bound]
    ring
  rw [affine]
  linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hθ'),
    mul_le_mul_of_nonneg_left hhi hθ]

end
end MMSFormal.Certificates.LargeRoot
