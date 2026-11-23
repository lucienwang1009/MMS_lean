import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveCircuit
import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveMarked
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveGrid

namespace MMSFormal.MomentTwelve.Band
open Finset Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour
open TwoMark.Archive (exprSum exprSum_val monomial monomial_val)
open OneMark.Continuous (BasisTerm)
open OneMark.Continuous.Control (sumN)
open private evm evs evone sum_val evn evp from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkCheck
open private rangeSum sumFlatten from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBasis

def polys (r : Archive.BandRow) (b : Bool) := if b then r.selected else r.omitted

def shiftExpr (cs : List ℤ) (l t : ℕ) (x W : Expr) :=
  sumN (fun i => if l ≤ i then rational ((cs.getD i 0:ℚ)*(i.choose l:ℚ)) *
    monomial x (i-l) * monomial W (12-t-(i-l)) else 0) cs.length

theorem shiftExpr_val (cs : List ℤ) (l t : ℕ) (x W : Expr) (a b c d : ℝ) :
    (shiftExpr cs l t x W).val a b c d = shift cs l t (x.val a b c d) (W.val a b c d) := by
  simp only [shiftExpr,shift,sum_val]
  apply sum_congr rfl
  intro i hi
  split <;> simp [evm,rational_val,monomial_val,Expr.val, *]

def branchBasis (cs : List ℤ) (b : Bool) (p u y : Expr) : List BasisTerm :=
  let A := p*(1-p)
  let W := 1-p*u
  let X := (if b then 1-p else -p)*y
  let mass := if b then p else 1-p
  (List.range cs.length).flatMap fun l => (shapes l).map fun e =>
    (some e.1, mass*shiftExpr cs l e.1.length X W * monomial A (6-e.1.length) *
      monomial (W^2-A*y^2) e.1.length * weightExpr e.2 1 (if b then 1 else 0) p u)

def markBasis (r : Archive.BandRow) (p u y : Expr) : List BasisTerm :=
  let den := monomial (p*(1-p)) 6 * monomial (1-p*u) 12 * tailExpr 0 1 p u
  (none, -(den*p*rational (r.multiplier*(r.scale:ℚ)))) ::
    (branchBasis r.omitted false p u y ++ branchBasis r.selected true p u y)

theorem branchBasis_val (cs : List ℤ) (b : Bool) (p u y : Expr) (a v z d : ℝ) (f : List ℕ → ℝ) :
    ((branchBasis cs b p u y).map (realTerm f a v z d)).sum =
      (if b then p.val a v z d else 1-p.val a v z d) *
        markBranch cs b (p.val a v z d) (u.val a v z d) (y.val a v z d) f := by
  let mass := if b then p.val a v z d else 1-p.val a v z d
  have piece (l : ℕ) (e : Shape) : realTerm f a v z d (some e.1,
      (if b then p else 1-p) * shiftExpr cs l e.1.length ((if b then 1-p else -p)*y) (1-p*u) *
      monomial (p*(1-p)) (6-e.1.length) * monomial ((1-p*u)^2-(p*(1-p))*y^2) e.1.length *
      weightExpr e.2 1 (if b then 1 else 0) p u) =
      mass * (markPiece cs b (p.val a v z d) (u.val a v z d) (y.val a v z d) l e * f e.1) := by
    cases b <;> simp only [mass,markPiece,realTerm,Option.elim,Bool.false_eq_true,if_false,if_true,
      evm,evs,evn,evone,shiftExpr_val,monomial_val,weightExpr_val,evp] <;> ring
  simp only [branchBasis,List.map_flatMap,List.map_map,Function.comp_def,sumFlatten,piece,
    markBranch,mul_sum]
  rw [←rangeSum]
  congr 1
  apply List.map_congr_left
  intro l _
  exact List.sum_map_mul_left ..

theorem markBasis_val (r : Archive.BandRow) (p u y : Expr) (a v z d : ℝ) (f : List ℕ → ℝ) :
    ((markBasis r p u y).map (realTerm f a v z d)).sum =
      markPart (polys r) (p.val a v z d*(r.multiplier:ℝ)*(r.scale:ℝ))
        (p.val a v z d) (u.val a v z d) (y.val a v z d) f := by
  simp only [markBasis,List.map_cons,List.map_append,List.sum_cons,List.sum_append,branchBasis_val,
    realTerm,Option.elim,one_mul,markPart,markDen,polys,Bool.false_eq_true,if_false,if_true,
    evn,evm,evs,evone,monomial_val,tailExpr_val,rational_val,Rat.cast_mul,Rat.cast_intCast]
  ring

end MMSFormal.MomentTwelve.Band
