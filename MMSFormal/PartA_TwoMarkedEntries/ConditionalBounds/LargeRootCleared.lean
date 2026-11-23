import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootScore

/-! Denominators for clearing the support-based quartic estimate. -/
namespace MMSFormal.Certificates.LargeRoot
open MMS37.Branch
noncomputable section

def denEnergy (p t : ℝ) := p*(1-p)*(1-2*t)
def numEnergy (p t M D : ℝ) :=
  let V := 1-2*t
  (1-t)*V - p*(1-p)*(V*(M^2+D^2)+t*(M-D)^2)

theorem energy_eq_div (p t M D : ℝ) (hP : p*(1-p) ≠ 0) (hV : 1-2*t ≠ 0) :
    energy p t M D = numEnergy p t M D / denEnergy p t := by
  unfold energy numEnergy denEnergy
  apply (eq_div_iff (mul_ne_zero hP hV)).mpr
  generalize h₁ : p*(1-p) = P at *
  generalize h₂ : 1-2*t = V at *
  field_simp [hP,hV] <;> ring

def scoreScale (p t : ℝ) :=
  let V := 1-2*t
  (1-t)*(p*(1-p))^2*V^4*(V-t)*((V-2*t)*(V-3*t))

end
end MMSFormal.Certificates.LargeRoot
