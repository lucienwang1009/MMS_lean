import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightData
import MMSFormal.PartC_ExactVerification.TwoMark.TwoMarkCell

namespace MMSFormal.TwoMark.Archive
open Certificates.LargeRoot Certificates.LowerFour Certificates.SignPolynomial

def exprSum (f : α → Expr) (xs : List α) : Expr :=
  xs.foldr (fun x a => f x + a) 0

theorem exprSum_val (f : α → Expr) (xs : List α) (x y z w : ℝ) :
    (exprSum f xs).val x y z w = (xs.map (fun a => (f a).val x y z w)).sum := by
  induction xs with
  | nil => simp [exprSum,Expr.val]
  | cons h t ih =>
    change (f h).val x y z w + (exprSum f t).val x y z w = _
    simp only [List.map_cons,List.sum_cons,ih]

/-- Discard zero powers in the circuit before the packed computation. -/
def monomial (a : Expr) : ℕ → Expr
  | 0 => 1
  | 1 => a
  | n+2 => a^(n+2)

theorem monomial_val (a : Expr) (n : ℕ) (x y z w : ℝ) :
    (monomial a n).val x y z w = (a.val x y z w)^n := by
  cases n with
  | zero => simp [monomial,Expr.val]
  | succ n => cases n <;> simp [monomial,Expr.val]

end MMSFormal.TwoMark.Archive
