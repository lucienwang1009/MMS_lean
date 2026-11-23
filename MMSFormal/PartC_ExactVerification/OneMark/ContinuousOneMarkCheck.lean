import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkPolynomial
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkData
import MMSFormal.PartC_ExactVerification.OneMark.MomentEightCircuit

namespace MMSFormal.OneMark.Continuous
open Finset Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour
open TwoMark.Archive (exprSum exprSum_val monomial monomial_val)

structure Params where
  pLo : ℚ
  pHi : ℚ
  uLo : ℚ
  uHi : ℚ
  yLo : ℚ
  yHi : ℚ

def Params.box (b : Params) : TwoMark.Box :=
  ⟨b.pLo,b.pHi,b.uLo,b.uHi,b.yLo,b.yHi,0,0⟩

namespace Control
def prod (f : ℕ → Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => prod f n * f n

private theorem prod_val (f : ℕ → Expr) (n : ℕ) (x u z w : ℝ) :
    (prod f n).val x u z w = ∏ i ∈ range n, (f i).val x u z w := by
  induction n with
  | zero => simp [prod,Expr.val]
  | succ n ih => rw [prod,prod_range_succ]; exact congrArg (· * (f n).val x u z w) ih

def sumN (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | n+1 => sumN f n + f n

private theorem sum_val (f : ℕ → Expr) (n : ℕ) (x u z w : ℝ) :
    (sumN f n).val x u z w = ∑ i ∈ range n, (f i).val x u z w := by
  induction n with
  | zero => simp [sumN,Expr.val]
  | succ n ih => rw [sumN,sum_range_succ]; exact congrArg (· + (f n).val x u z w) ih

def head (j : ℕ) (b : Bool) (p u : Expr) := monomial p j *
  prod (fun i => 1-rational ((i+(if b then 1 else 0):ℕ):ℚ)*u) j

def tail (j : ℕ) (p u : Expr) :=
  prod (fun i => 1-rational ((j+i+1:ℕ):ℚ)*p*u) (8-j)

def weight (terms : List (ℕ × ℤ)) (b : Bool) (p u : Expr) :=
  exprSum (fun e => rational (e.2:ℚ) * head e.1 b p u * tail e.1 p u) terms

def shift (cs : List ℤ) (l t : ℕ) (x W : Expr) :=
  sumN (fun i => if l ≤ i then rational ((cs.getD i 0:ℚ)*(i.choose l:ℚ)) *
          monomial x (i-l) * monomial W (8-t-(i-l)) else 0) cs.length

def piece (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ)
    (l : ℕ) (e : List ℕ × List (ℕ × ℤ)) :=
  let A := p*(1-p)
  let W := 1-p*u
  let x := (if b then 1-p else -p)*y
  let t := e.1.length
  shift cs l t x W * monomial A (4-t) * monomial (W^2-A*y^2) t *
      rational (draw e.1) * weight e.2 b p u

def branch (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ) :=
  sumN (fun l => exprSum (piece cs b p u y draw l) (shapes l)) cs.length

def circuit (r : Row) (draw : List ℕ → ℚ) (p u y _ : Expr) :=
  let den := 2*monomial (p*(1-p)) 4 * monomial (1-p*u) 8 * tail 0 p u
  (1-p)*branch (r.polys false) false p u y draw +
      p*branch (r.polys true) true p u y draw - den*p*rational (10^10)

variable (x v z w : ℝ)
private theorem eva (a b : Expr) : (a+b).val x v z w = a.val x v z w + b.val x v z w := rfl
private theorem evs (a b : Expr) : (a-b).val x v z w = a.val x v z w - b.val x v z w := rfl
private theorem evm (a b : Expr) : (a*b).val x v z w = a.val x v z w * b.val x v z w := rfl
private theorem evn (a : Expr) : (-a).val x v z w = -a.val x v z w := rfl
private theorem evp (a : Expr) (n : ℕ) : (a^n).val x v z w = a.val x v z w ^ n := rfl
private theorem evl (n : ℕ) : (OfNat.ofNat n:Expr).val x v z w = n := by
  change (n:ℝ) / (max 1 1 : ℕ) = _; simp

private theorem evone : (1:Expr).val x v z w = 1 := by simp [Expr.val]
private theorem evtwo : (2:Expr).val x v z w = 2 := by norm_num [Expr.val]

private theorem head_val (j : ℕ) (b : Bool) (p u : Expr) :
    (head j b p u).val x v z w = headNum j b (p.val x v z w) (u.val x v z w) := by
  simp only [head,headNum,evm,evs,evone,evtwo,prod_val,monomial_val,rational_val,Rat.cast_natCast,
    Nat.cast_one]

theorem tail_val (j : ℕ) (p u : Expr) :
    (tail j p u).val x v z w = tailDen j (p.val x v z w) (u.val x v z w) := by
  simp only [tail,tailDen,prod_val,evs,evone,evtwo,evm,rational_val,Rat.cast_natCast,Nat.cast_one]

private theorem weight_val (terms : List (ℕ × ℤ)) (b : Bool) (p u : Expr) :
    (weight terms b p u).val x v z w = weightNum terms b (p.val x v z w) (u.val x v z w) := by
  simp only [weight,weightNum,exprSum_val,evm,rational_val,Rat.cast_intCast,head_val,tail_val]

private theorem shift_val (cs : List ℤ) (l t : ℕ) (X W : Expr) :
    (shift cs l t X W).val x v z w = shiftNum cs l t (X.val x v z w) (W.val x v z w) := by
  simp only [shift,shiftNum,sum_val]
  apply sum_congr rfl
  intro i _
  split <;> simp [evm,rational_val,monomial_val,Expr.val, *]

theorem piece_val (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ)
    (l : ℕ) (e : List ℕ × List (ℕ × ℤ)) :
    (piece cs b p u y draw l e).val x v z w =
    pieceWith cs b (p.val x v z w) (u.val x v z w) (y.val x v z w) (fun sh => (draw sh:ℝ)) l e := by
  cases b <;> simp only [pieceWith,piece,Bool.false_eq_true,if_false,if_true,evs,evm,evone,evtwo,evn,evp,
    monomial_val,shift_val,rational_val,weight_val,Nat.cast_one]

private theorem branch_val (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ) :
    (branch cs b p u y draw).val x v z w =
    branchWith cs b (p.val x v z w) (u.val x v z w) (y.val x v z w) (fun sh => (draw sh:ℝ)) := by
  simp only [branch,branchWith,sum_val,exprSum_val,piece_val]

theorem circuit_val (r : Row) (draw : List ℕ → ℚ) (p u y d : Expr) :
    (circuit r draw p u y d).val x v z w =
    functionPart r.polys (10^10) (p.val x v z w) (u.val x v z w) (y.val x v z w) (fun sh => (draw sh:ℝ)) := by
  simp only [circuit,functionPart,denominator,evs,evm,eva,evone,evtwo,branch_val,monomial_val,rational_val,
    tail_val,Nat.cast_one]
  push_cast
  ring
end Control

def partCheck (r : Row) (b : Params) (draw : List ℕ → ℚ) : Bool :=
  (b.box.circuit (Control.circuit r draw)).packedPass

theorem part_nonneg (r : Row) (b : Params) (draw : List ℕ → ℚ) (pass : partCheck r b draw = true)
    {p u y : ℝ} (hp : (b.pLo:ℝ) ≤ p ∧ p ≤ b.pHi) (hu : (b.uLo:ℝ) ≤ u ∧ u ≤ b.uHi)
    (hy : (b.yLo:ℝ) ≤ y ∧ y ≤ b.yHi) :
    0 ≤ functionPart r.polys (10^10) p u y (fun sh => (draw sh:ℝ)) :=
  b.box.nonneg (Control.circuit r draw) (fun p u y _ => functionPart r.polys (10^10) p u y (fun sh => (draw sh:ℝ))) (fun p u y d x v z w => Control.circuit_val x v z w r draw p u y d)
    pass hp hu hy (D := 0) (by simp [Params.box])

end MMSFormal.OneMark.Continuous
