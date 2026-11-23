import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveZero
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast
import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive

namespace MMSFormal.MomentTwelve.Band
open Finset Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour
open TwoMark.Archive (exprSum exprSum_val monomial monomial_val)
open OneMark.Continuous (BasisTerm)
open OneMark.Continuous.Control (prod)
open private prod_val evm evs evone from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkCheck
open private rangeSum sumFlatten from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBasis

def headExpr (j b : ℕ) (p u : Expr) := monomial p j * prod (fun i => 1-rational ((i+b:ℕ):ℚ)*u) j
def tailExpr (j a : ℕ) (p u : Expr) := prod (fun i => 1-rational ((j+i+a:ℕ):ℚ)*p*u) (12-j)
def weightExpr (terms : List (ℕ × ℤ)) (a b : ℕ) (p u : Expr) :=
  exprSum (fun e => rational (e.2:ℚ)*headExpr e.1 b p u*tailExpr e.1 a p u) terms

def zeroBasis (r : Archive.BandRow) (p u : Expr) : List BasisTerm :=
  let A := p*(1-p)
  let W := 1-p*u
  let target := - (monomial A 6 * tailExpr 0 0 p u * p * rational (r.multiplier * (r.scale:ℚ)))
  (none,target) :: (List.range r.omitted.length).flatMap (fun l =>
    (shapes l).map (fun e =>
      (some e.1, rational (r.omitted.getD l 0:ℚ) * monomial A (6-e.1.length) * monomial W e.1.length *
        weightExpr e.2 0 0 p u)))

noncomputable def realTerm (draw : List ℕ → ℝ) (x v z d : ℝ) (e : BasisTerm) :=
  e.1.elim 1 draw * e.2.val x v z d

theorem realTerm_cast (x v z d : ℝ) (f : List ℕ → ℚ) (t : BasisTerm) :
    BasisTerm.realValue x v z d f t = realTerm (fun s => (f s:ℝ)) x v z d t := by
  rcases t with ⟨_ | a,e⟩ <;> simp [BasisTerm.realValue,OneMark.Continuous.BasisTerm.weight,realTerm]

variable (x v z d : ℝ)

theorem headExpr_val (j b : ℕ) (p u : Expr) :
    (headExpr j b p u).val x v z d = headNum j b (p.val x v z d) (u.val x v z d) := by
  simp only [headExpr,headNum,monomial_val,prod_val,evm,evs,evone,rational_val,Rat.cast_natCast]

theorem tailExpr_val (j a : ℕ) (p u : Expr) :
    (tailExpr j a p u).val x v z d = tailDen j a (p.val x v z d) (u.val x v z d) := by
  simp only [tailExpr,tailDen,prod_val,evm,evs,evone,rational_val,Rat.cast_natCast]

theorem weightExpr_val (terms : List (ℕ × ℤ)) (a b : ℕ) (p u : Expr) :
    (weightExpr terms a b p u).val x v z d = weights terms a b (p.val x v z d) (u.val x v z d) := by
  simp only [weightExpr,weights,exprSum_val,evm,headExpr_val,tailExpr_val,rational_val,Rat.cast_intCast]

theorem zeroBasis_val (r : Archive.BandRow) (p u : Expr) (draw : List ℕ → ℝ) :
    ((zeroBasis r p u).map (realTerm draw x v z d)).sum =
      zeroPart r.omitted (p.val x v z d * (r.multiplier:ℝ) * (r.scale:ℝ))
        (p.val x v z d) (u.val x v z d) draw := by
  simp only [zeroBasis,List.map_cons,List.sum_cons,List.map_flatMap,sumFlatten,List.map_map,Function.comp_def]
  have pieces (l : ℕ) : ((shapes l).map (fun e => realTerm draw x v z d (some e.1,
      rational (r.omitted.getD l 0:ℚ) * monomial (p*(1-p)) (6-e.1.length) *
      monomial (1-p*u) e.1.length * weightExpr e.2 0 0 p u))).sum =
      (r.omitted.getD l 0:ℝ) * ((shapes l).map (fun e =>
      zeroPiece (p.val x v z d) (u.val x v z d) e * draw e.1)).sum := by
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    simp only [realTerm,Option.elim,evm,evs,evone,monomial_val,weightExpr_val,rational_val,
      Rat.cast_intCast,zeroPiece]
    ring
  simp_rw [pieces]
  rw [rangeSum]
  simp only [realTerm,Option.elim,one_mul,zeroPart,zeroDen,
    show ∀ a : Expr, (-a).val x v z d = -a.val x v z d from fun _ => rfl,
    evm,evs,evone,rational_val,Rat.cast_mul,Rat.cast_intCast,monomial_val,tailExpr_val]
  ring

end MMSFormal.MomentTwelve.Band
