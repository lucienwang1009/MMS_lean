import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondSigns
import Mathlib.Tactic.FinCases

namespace MMSFormal.Edition24.Second
open MMSFormal.TwoMark (Box)

structure Row where
  boundary : Bool
  l : ℚ
  u : ℚ
  tlo : ℚ
  thi : ℚ
  mlo : ℚ
  mhi : ℚ
  dlo : ℚ
  dhi : ℚ
  neglo : ℚ
  neghi : ℚ
  B : ℚ
  s : ℚ
  B1 : ℚ
  z1 : ℚ
  f₀ : ℚ
  f₁ : ℚ
  f₂ : ℚ

/-- Four bands below the diagonal; four boundary subcases in the upper corner.
The upper corner uses the actual 11 probability. Below the diagonal 11 is
supplied by induction. -/
def rows : Fin 8 → Row
  | 0 => ⟨false,2/9,6/25,0,6/275,13/10,3/2,13/10,3/2,0,1/10,3,1/16,3153/1000,4064/1000,141/1000,813/1000,0⟩
  | 1 => ⟨false,2/9,6/25,0,6/275,7/5,3/2,13/10,3/2,1/10,1/5,3,11/100,3153/1000,5129/1000,1315/10000,887/1000,0⟩
  | 2 => ⟨false,6/25,1/4,0,1/44,13/10,3/2,13/10,3/2,0,1/10,3,1/16,3,4406/1000,141/1000,8529/10000,0⟩
  | 3 => ⟨false,6/25,1/4,0,1/44,7/5,3/2,13/10,3/2,1/10,1/5,3,11/100,3,5656/1000,1315/10000,915/1000,0⟩
  | 4 => ⟨true,0,0,1/53,1/45,5/4,131/100,13/10,33/25,13/10,33/25,3286/1000,103/1000,3,40788/10000,1547/10000,8257/10000,1193/10000⟩
  | 5 => ⟨true,0,0,0,1/57,5/4,131/100,13/10,33/25,13/10,33/25,3,103/1000,3,40788/10000,1547/10000,8257/10000,1330/10000⟩
  | 6 => ⟨true,0,0,0,1/45,5/4,131/100,33/25,27/20,33/25,27/20,3286/1000,150/1000,3,42147/10000,1547/10000,8378/10000,1074/10000⟩
  | 7 => ⟨true,0,0,0,1/45,5/4,131/100,27/20,7/5,27/20,7/5,3286/1000,234/1000,3,44360/10000,1547/10000,8551/10000,815/10000⟩

def Row.box (r : Row) : Box := ⟨r.l,r.u,r.tlo,r.thi,r.mlo,r.mhi,r.dlo,r.dhi⟩
def Row.negbox (r : Row) : Box := {r.box with dLo:=r.neglo,dHi:=r.neghi}
def Row.j (r : Row) : ℕ := if r.boundary then 2 else 0
def Row.negScore (r : Row) := if r.boundary then r.f₂ else r.f₀
def Row.both (r : Row) := if r.boundary then some r.f₂ else none

def Row.check (r : Row) (i : Fin 7) := match i with
  | 0 => Checked r.negbox r.boundary (!r.boundary) (.standardized r.j (r.s^2) true)
  | 1 => Checked r.box r.boundary false (.standardized 1 r.z1 false)
  | 2 => Checked r.box r.boundary false (.fourthLow r.j r.B)
  | 3 => Checked r.box r.boundary false (.fourthHigh r.j r.B)
  | 4 => Checked r.box r.boundary false (.fourthLow 1 r.B1)
  | 5 => Checked r.box r.boundary false (.fourthHigh 1 r.B1)
  | 6 => Checked r.box r.boundary false (.score r.f₀ r.f₁ r.both)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_checked (r : Fin 8) (i : Fin 7) : (rows r).check i=true := by
  fin_cases r <;> fin_cases i <;> decide +kernel

def Row.Arithmetic (R : Row) : Prop :=
    (0:ℝ) ≤ R.s ∧ (R.s:ℝ)<3/2 ∧ 1<(R.z1:ℝ) ∧ 1≤(R.B1:ℝ) ∧
    (R.f₁:ℝ)≤1 ∧ (R.negScore:ℝ)≤1 ∧
    (R.f₁:ℝ)≤((R.z1:ℝ)-1)^2/(((R.z1:ℝ)-1)^2+(R.B1:ℝ)-1) ∧
    (R.negScore:ℝ)≤128*((3/2-(R.s:ℝ))^2*(1+(3/2:ℝ)^2)-(R.B:ℝ)+2*(3/2:ℝ)^2-(3/2:ℝ)^4)/(5*(3/2:ℝ)-3*(R.s:ℝ))^4 ∧
    (R.boundary=true → (R.f₀:ℝ)≤1547/10000)

theorem row_arith (r : Fin 8) : (rows r).Arithmetic := by
  fin_cases r <;> norm_num [Row.Arithmetic,rows,Row.negScore]

end MMSFormal.Edition24.Second
