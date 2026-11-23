import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootCleared
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignArithmetic

/-! Integer-coefficient computations for the two endpoint scores. The same
polynomial circuit is interpreted over reals and over four formal variables. -/
namespace MMSFormal.Certificates.LowerFour
open LargeRoot MMS37.Branch SignPolynomial

structure Four (R : Type) where
  q1 : R
  q2 : R
  q3 : R
  q4 : R

def Four.map (f : R → S) (q : Four R) : Four S := ⟨f q.q1, f q.q2, f q.q3, f q.q4⟩
noncomputable def Four.ofQuartic (q : Quartic) : Four ℝ := ⟨q.c1,q.c2,q.c3,q.c4⟩

def rational (r : ℚ) : Expr := .const r.num r.den

theorem rational_val (r : ℚ) (x v z d : ℝ) : (rational r).val x v z d = (r:ℝ) := by
  simp [rational,Expr.val, max_eq_right (Nat.one_le_iff_ne_zero.mpr r.den_nz), Rat.cast_def]

def witnessCoeffs : Witness → Four ℚ
  | .zero => ⟨0,0,0,0⟩
  | .square i j =>
    let a : ℚ := i/128
    let b : ℚ := j/128
    ⟨2*a,-(a^2+2*b),2*a*b,-b^2⟩
  | .contact i j =>
    let a : ℚ := i/128
    let b : ℚ := j/128
    let g := 2*b*(2*b+a)/(3*b+a)
    let z := 1/(b*(a+b)^2*(g-b))
    ⟨z*g*a^2,z*(2*a*g-a^2),z*(g-2*a),-z⟩

theorem witness_val (w : Witness) (x v z d : ℝ) :
    ((witnessCoeffs w).map rational).map (Expr.val x v z d) = Four.ofQuartic w.quartic := by
  cases w <;> simp [Four.map,Four.ofQuartic,witnessCoeffs,rational_val,Witness.quartic,
    sqQuartic,contact,contactNorm,gamma]

section Circuit
variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R] [HPow R ℕ R]
    [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 6]

/-- One branch multiplied by the common positive score denominator.
Y/V is the endpoint, and E/(P*V) is the centered residual energy. -/
def core (P V T C L s r N cap d E Y mass : R) (q : Four R) : R :=
  let W := s*r*E
  let dm := fun n : ℕ => d^n*P^(2:ℕ)*V^(4-n)*T*L
  let wm := fun n : ℕ => d^n*W*P*V^(2-n)*L
  let fm := 3*s*r*N*E^(2:ℕ)*V + cap*W*P*L*Y^(2:ℕ)
  let third := (q.q3*V+4*d*q.q4)*(r-s)*W*P*C*Y
  mass * (q.q1*dm 1+q.q2*(dm 2+wm 0)+q.q3*(dm 3+3*wm 1)+q.q4*(dm 4+6*wm 2+fm)+third)

def weightedTerm (p t M D Y cap : R) (j : Marks) (q : Four R) : R :=
  let V := 1-2*t
  let P := p*(1-p)
  let E := (1-t)*V-P*(V*(M^(2:ℕ)+D^(2:ℕ))+t*(M-D)^(2:ℕ))
  let s := match j with | .neither => p-0*t | .both => p-2*t | _ => p-1*t
  let r := V-s
  let d := (match j with | .neither => 0 | .minimumOnly => -D | .maximumOnly => M | .both => M-D)*V+s*(D-M)
  let mass := match j with | .neither => (1-p)*(1-p-t) | .both => p*(p-t) | _ => P
  core P V (V-t) (V-3*t) ((V-2*t)*(V-3*t)) s r ((s-t)*(r-t)) cap d E Y mass q

def endpointNum (upper : Bool) (t M D : R) : R :=
  (if upper then M else -D)*(1-2*t)-(D-M)*t

def scale (p t : R) : R :=
  let V := 1-2*t
  (1-t)*(p*(1-p))^(2:ℕ)*V^(4:ℕ)*(V-t)*((V-2*t)*(V-3*t))
end Circuit

def capRat : Marks → ℚ
  | .neither => 0 | .both => 13/100 | _ => 7/200

def eterm (caps : Marks → ℚ) (p t M D Y : Expr) (j : Marks) : Witness → Expr
  | .zero => 0
  | w => weightedTerm p t M D Y (rational (caps j)) j ((witnessCoeffs w).map rational)

def gap (caps : Marks → ℚ) (p t M D : Expr) (row : WitnessRow) (upper : Bool) : Expr :=
  let f j := eterm caps p t M D (endpointNum upper t M D) j (row.get j)
  f .neither + f .minimumOnly + f .maximumOnly + f .both - p*scale p t

private theorem val_add (a b : Expr) (x v z d : ℝ) : (a+b).val x v z d = a.val x v z d+b.val x v z d := rfl
private theorem val_sub (a b : Expr) (x v z d : ℝ) : (a-b).val x v z d = a.val x v z d-b.val x v z d := rfl
private theorem val_mul (a b : Expr) (x v z d : ℝ) : (a*b).val x v z d = a.val x v z d*b.val x v z d := rfl
private theorem val_neg (a : Expr) (x v z d : ℝ) : (-a).val x v z d = -a.val x v z d := rfl
private theorem val_pow (a : Expr) (n : ℕ) (x v z d : ℝ) : (a^n).val x v z d = a.val x v z d^n := rfl
private theorem val_nat (n : ℕ) (x v z d : ℝ) : (OfNat.ofNat n : Expr).val x v z d = n := by
  change ((n:ℤ):ℝ)/(max 1 1 : ℕ)=n
  simp

private theorem raw_term_val (caps : Marks → ℚ) (p t M D Y : Expr) (j : Marks) (q : Four Expr) (x v z d : ℝ) :
    (weightedTerm p t M D Y (rational (caps j)) j q).val x v z d =
      weightedTerm (p.val x v z d) (t.val x v z d) (M.val x v z d) (D.val x v z d)
        (Y.val x v z d) (caps j : ℝ) j (q.map (Expr.val x v z d)) := by
  cases j <;> dsimp only [weightedTerm,core,Four.map] <;> simp only [val_add,val_sub,val_neg,val_mul,val_pow,
    val_nat 0,val_nat 1,val_nat 2,val_nat 3,val_nat 4,val_nat 6,rational_val] <;> norm_num

private theorem term_val (caps : Marks → ℚ) (p t M D Y : Expr) (j : Marks) (w : Witness) (x v z d : ℝ) :
    (eterm caps p t M D Y j w).val x v z d =
      weightedTerm (p.val x v z d) (t.val x v z d) (M.val x v z d) (D.val x v z d)
        (Y.val x v z d) (caps j : ℝ) j (Four.ofQuartic w.quartic) := by
  cases w with
  | zero => dsimp only [eterm,weightedTerm,core,Four.ofQuartic,Witness.quartic]; simp [val_nat 0]
  | contact a b => rw [eterm,raw_term_val,witness_val] <;> simp
  | square a b => rw [eterm,raw_term_val,witness_val] <;> simp

theorem gap_val (caps : Marks → ℚ) (p t M D : Expr) (row : WitnessRow) (upper : Bool) (x v z d : ℝ) :
    let ev := Expr.val x v z d
    (gap caps p t M D row upper).val x v z d =
      Marks.total (fun j => weightedTerm (ev p) (ev t) (ev M) (ev D)
        (endpointNum upper (ev t) (ev M) (ev D)) (caps j:ℝ) j (Four.ofQuartic (row.get j).quartic)) -
      ev p*scoreScale (ev p) (ev t) := by
  cases upper <;> simp only [gap,Marks.total,term_val,endpointNum,scale,scoreScale,
    val_add,val_sub,val_neg,val_mul,val_pow,val_nat 0,val_nat 1,val_nat 2,val_nat 3,Bool.false_eq_true,ite_false,ite_true] <;> norm_num [val_neg]

end MMSFormal.Certificates.LowerFour
