import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkCheck

namespace MMSFormal.OneMark.Continuous
open Finset Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour
open TwoMark.Archive (monomial monomial_val)

-- A missing shape indexes the constant term -p times the denominator.
abbrev BasisTerm := Option (List ℕ) × Expr

def BasisTerm.weight (t : BasisTerm) (draw : List ℕ → ℚ) : ℚ :=
  t.1.elim 1 draw

private def branchTerms (cs : List ℤ) (selected : Bool) (p u y : Expr) : List BasisTerm :=
  let mass := if selected then p else (1-p)
  (List.range cs.length).flatMap fun l =>
    (shapes l).map fun e =>
      (some e.1, mass* Control.piece cs selected p u y (fun _ => 1) l e)

def basis (r : Row) (p u y : Expr) : List BasisTerm :=
  let den := 2*monomial (p*(1-p)) 4 * monomial (1-p*u) 8 * Control.tail 0 p u
  (none, -(den*p*rational (10^10))) ::
    (branchTerms (r.polys false) false p u y ++ branchTerms (r.polys true) true p u y)

noncomputable def BasisTerm.realValue (x v z w : ℝ) (draw : List ℕ → ℚ) (t : BasisTerm) : ℝ :=
  (t.weight draw : ℝ) * t.2.val x v z w

private theorem rangeSum {f : ℕ → ℝ} (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

private theorem term_eval (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ) (x v z w : ℝ)
    (l : ℕ) (e : List ℕ × List (ℕ × ℤ)) :
    BasisTerm.realValue x v z w draw (some e.1, (if b then p else 1-p) *
        Control.piece cs b p u y (fun _ => 1) l e) =
    (if b then p.val x v z w else (1-p.val x v z w)) *
        pieceWith cs b (p.val x v z w) (u.val x v z w) (y.val x v z w) (fun sh => (draw sh:ℝ)) l e := by
  have one : (1:Expr).val x v z w = 1 := by simp [Expr.val]
  cases b <;>
    simp only [BasisTerm.realValue,BasisTerm.weight,Option.elim,Bool.false_eq_true,if_false,if_true,
      show ∀ a b : Expr, (a*b).val x v z w = a.val x v z w * b.val x v z w from fun _ _ => rfl,
      show ∀ a b : Expr, (a-b).val x v z w = a.val x v z w - b.val x v z w from fun _ _ => rfl,
      one,Control.piece_val,pieceWith,Rat.cast_one] <;> ring

private theorem sumFlatten (f : α → List ℝ) (xs : List α) : (xs.flatMap f).sum = (xs.map (fun i => (f i).sum)).sum := by
  induction xs with | nil => rfl | cons a xs ih => simp [List.flatMap_cons,ih]

private theorem branches_eval (cs : List ℤ) (b : Bool) (p u y : Expr) (draw : List ℕ → ℚ) (x v z w : ℝ) :
    ((branchTerms cs b p u y).map (BasisTerm.realValue x v z w draw)).sum =
    (if b then p.val x v z w else 1-p.val x v z w) *
        branchWith cs b (p.val x v z w) (u.val x v z w) (y.val x v z w) (fun sh => (draw sh:ℝ)) := by
  simp only [branchTerms,List.map_flatMap,List.map_map,Function.comp_def,sumFlatten,
    branchWith,mul_sum,term_eval]
  rw [← rangeSum]
  congr 1
  apply List.map_congr_left
  intro l _
  induction shapes l with
  | nil => simp
  | cons h t ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem basis_eval (r : Row) (p u y : Expr) (draw : List ℕ → ℚ) (x v z w : ℝ) :
    ((basis r p u y).map (BasisTerm.realValue x v z w draw)).sum =
    functionPart r.polys (10^10) (p.val x v z w) (u.val x v z w) (y.val x v z w)
      (fun sh => (draw sh:ℝ)) := by
  simp only [basis,List.map_cons,List.map_append,List.sum_cons,List.sum_append,branches_eval,
    Bool.false_eq_true,if_true,if_false,functionPart]
  simp only [BasisTerm.realValue,BasisTerm.weight,Option.elim,denominator,
    show ∀ a b : Expr, (a*b).val x v z w = a.val x v z w * b.val x v z w from fun _ _ => rfl,
    show ∀ a b : Expr, (a-b).val x v z w = a.val x v z w - b.val x v z w from fun _ _ => rfl,
    show ∀ a : Expr, (-a).val x v z w = -a.val x v z w from fun _ => rfl,
    show (1:Expr).val x v z w = 1 from by simp [Expr.val],
    show (2:Expr).val x v z w = 2 from by norm_num [Expr.val],
    rational_val,Control.tail_val,monomial_val]
  push_cast
  ring

end MMSFormal.OneMark.Continuous
