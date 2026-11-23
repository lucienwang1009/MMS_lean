import MMSFormal.PartA_TwoMarkedEntries.UpperRanges.TriangleChecks

namespace MMSFormal.Edition24.TwoUpper
open Second
open TwoMark (Box)

/-- The low-D part of the large-maximum row. Split p into three intervals
and M into two. Each comparison is a cleared moment, scale, or mass inequality. -/
structure Cell where
  l : ℚ
  u : ℚ
  mlo : ℚ
  mhi : ℚ
  B₀ : ℚ
  B₁ : ℚ
  τ : ℚ
  z : ℚ
  f₀ : ℚ
  f₁ : ℚ
  squared : Bool

def cells : Fin 6 → Cell :=
  ![⟨1/5,205/1000,3/2,31/20,326/100,386/100,157/1000,448/100,1069/10000,8175/10000,false⟩,
    ⟨1/5,205/1000,31/20,8/5,326/100,386/100,180/1000,501/100,1003/10000,8489/10000,true⟩,
    ⟨205/1000,211/1000,3/2,31/20,315/100,370/100,164/1000,457/100,1108/10000,8251/10000,true⟩,
    ⟨205/1000,211/1000,31/20,8/5,315/100,370/100,189/1000,512/100,1037/10000,8627/10000,true⟩,
    ⟨211/1000,223/1000,3/2,31/20,302/100,352/100,180/1000,468/100,1134/10000,8431/10000,true⟩,
    ⟨211/1000,223/1000,31/20,8/5,302/100,352/100,207/1000,526/100,1058/10000,8780/10000,true⟩]

def Cell.box (r : Cell) : Box := ⟨r.l,r.u,0,1/32,r.mlo,r.mhi,11/10,31/20⟩
def Cell.test (r : Cell) : Fin 7 → Check :=
  ![.fourthLow 0 r.B₀, .fourthHigh 0 r.B₀, .standardized 0 (r.τ^2) true,
    .fourthLow 1 r.B₁, .fourthHigh 1 r.B₁, .standardized 1 r.z false, .score r.f₀ r.f₁ none]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cell_checked (i : Fin 6) (j : Fin 7) :
    Checked (cells i).box false false ((cells i).test j) = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem cell_constants (i : Fin 6) :
    let r := cells i
    (0:ℝ) ≤ r.τ ∧ (r.τ:ℝ)<3/2 ∧ (1:ℝ)<r.z ∧ (r.f₀:ℝ)≤1 ∧ (r.f₁:ℝ)≤1 ∧
    (r.f₀:ℝ) ≤ 128*(((3/2:ℝ)-r.τ)^2*(1+(3/2:ℝ)^2)-r.B₀+2*(3/2:ℝ)^2-(3/2:ℝ)^4)/(5*(3/2:ℝ)-3*r.τ)^4 ∧
    (if r.squared then (r.f₁:ℝ) ≤ ((r.z:ℝ)-1)^2/(((r.z:ℝ)-1)^2+r.B₁-1)
     else (r.f₁:ℝ) ≤ (r.z:ℝ)/(1+r.z)) := by
  fin_cases i <;> norm_num [cells]

end MMSFormal.Edition24.TwoUpper
