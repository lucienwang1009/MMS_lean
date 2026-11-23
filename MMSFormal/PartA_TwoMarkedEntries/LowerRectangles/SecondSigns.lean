import MMSFormal.PartC_ExactVerification.TwoMark.TwoMarkCell

/-! The endpoint comparisons used in the second induction rectangle. The
polynomials below are the cleared variance, fourth-moment and mass inequalities. -/
namespace MMSFormal.Edition24.Second
open MMSFormal.Certificates MMSFormal.Certificates.LargeRoot
open MMSFormal.Certificates.LowerFour MMSFormal.Certificates.SignPolynomial
open MMSFormal.TwoMark (Box)

inductive Check where
  | fourthLow (j : ℕ) (B : ℚ)
  | fourthHigh (j : ℕ) (B : ℚ)
  | standardized (j : ℕ) (z : ℚ) (upper : Bool)
  | score (f₀ f₁ : ℚ) (f₂ : Option ℚ)
  deriving Inhabited

section
variable {R : Type} [Add R] [Mul R] [Sub R] [OfNat R 1] [OfNat R 2] [OfNat R 3]
def Check.poly (q : ℚ → R) (test : Check) (p t M D : R) : R :=
  let V := 1-2*t
  let P := p*(1-p)
  let parts (j : ℕ) := p-q j*t
  let C j := parts j*(V-parts j)
  let cd := V*(V-t)
  let K j := (parts j-t)*(V-parts j-t)
  let kd := (V-2*t)*(V-3*t)
  match test with
  | .fourthLow j B => q B*C j*kd-3*K j*cd
  | .fourthHigh j B => q B*C j*kd-(kd-3*K j)*cd
  | .standardized j z upper =>
    let E := (1-t)*V-P*(V*(M*M+D*D)+t*(M-D)*(M-D))
    let d := (if j=0 then q 0 else if j=1 then M else M-D)*V+parts j*(D-M)
    let A := d*d*cd*P
    let W := q z*C j*E*V
    if upper then W-A else A-W
  | .score f₀ f₁ f₂ =>
    let both := match f₂ with | some v => q v*V | none => p-2*t
    ((1-p)*(1-p-t)*q f₀+P*q f₁-p*(1-t))*V+p*(p-t)*both

def Check.onChart (q : ℚ → R) (test : Check) (boundary delta : Bool) (p t M z : R) : R :=
  test.poly q (if boundary then (1-t)*q (1/4) else p) t M (if delta then M-z else z)
end

open private val_add val_sub val_mul from MMSFormal.PartC_ExactVerification.TwoMark.SupportPolynomial in
open private val_nat from MMSFormal.PartC_ExactVerification.TwoMark.SupportPolynomial in
private theorem chk_val (test : Check) (boundary delta : Bool) (P T M D : Expr) (x v z d : ℝ) :
   (test.onChart rational boundary delta P T M D).val x v z d =
   test.onChart (Rat.cast : ℚ → ℝ) boundary delta (P.val x v z d) (T.val x v z d)
     (M.val x v z d) (D.val x v z d) := by
  cases test with
  | fourthLow j B | fourthHigh j B =>
    cases boundary <;> cases delta <;> simp only [Check.onChart,Check.poly,Bool.false_eq_true,if_false,if_true,
      val_sub,val_mul,rational_val,val_nat 1,val_nat 2,val_nat 3] <;> norm_num
  | standardized j z up =>
    cases boundary <;> cases delta <;> cases up <;> simp only [Check.onChart,Check.poly,
      Bool.false_eq_true,if_false,if_true]
    all_goals split_ifs <;> simp only [val_add,val_sub,val_mul,rational_val,val_nat 1,val_nat 2] <;> norm_num
  | score a b c =>
    cases c <;> cases boundary <;> cases delta <;> simp only [Check.onChart,Check.poly,
      Bool.false_eq_true,if_false,if_true,val_add,val_sub,val_mul,rational_val,val_nat 1,val_nat 2] <;> norm_num

def Checked (box : Box) (boundary delta : Bool) (test : Check) :=
  (box.circuit (test.onChart rational boundary delta)).packedPass

theorem valid {box : Box} {boundary delta : Bool} {test : Check} (pass : Checked box boundary delta test=true)
    {p t M D : ℝ} (hp : (box.pLo:ℝ)≤p ∧ p≤box.pHi) (ht : (box.tLo:ℝ)≤t ∧ t≤box.tHi)
    (hm : (box.mLo:ℝ)≤M ∧ M≤box.mHi) (hd : (box.dLo:ℝ)≤D ∧ D≤box.dHi) :
    0≤test.onChart (Rat.cast : ℚ→ℝ) boundary delta p t M D :=
  box.nonneg _ _ (chk_val test boundary delta) pass hp ht hm hd

end MMSFormal.Edition24.Second
