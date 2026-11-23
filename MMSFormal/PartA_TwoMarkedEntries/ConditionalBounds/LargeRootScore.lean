import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootData

/-! Masses and centered moments of the four conditional sampling branches. -/
namespace MMSFormal.Certificates.LargeRoot

open MMS37.Branch
noncomputable section

/-- Residual squared norm after removing the two marked entries and recentering. -/
def energy (p t M D : ℝ) : ℝ :=
  (1-t)/(p*(1-p)) - M^2 - D^2 - (M-D)^2*t/(1-2*t)

structure BranchParameters where
  mean : ℝ
  mass : ℝ
  varianceFactor : ℝ
  h : ℝ
  skewFactor : ℝ
  cap : ℝ

def branchParameters (p t M D : ℝ) (j : Marks) : BranchParameters :=
  let count : ℝ := match j with | .neither => 0 | .both => 2 | _ => 1
  let shift := match j with
    | .neither => 0 | .minimumOnly => -D | .maximumOnly => M | .both => M-D
  let mass := match j with
    | .neither => (1-p)*(1-p-t)/(1-t)
    | .both => p*(p-t)/(1-t)
    | _ => p*(1-p)/(1-t)
  let cap := match j with | .neither => 0 | .both => 13/100 | _ => 7/200
  let V := 1-2*t
  let s := p-count*t
  let r := V-s
  ⟨shift+s*(D-M)/V, mass, s*r/(V*(V-t)), (s-t)*(r-t)/((V-2*t)*(V-3*t)),
    (r-s)/(V-2*t), cap⟩

def BranchParameters.rho (u : BranchParameters) : ℝ := 1-6*u.h

def Marks.total (f : Marks → ℝ) : ℝ :=
  f .neither + f .minimumOnly + f .maximumOnly + f .both

end
end MMSFormal.Certificates.LargeRoot
