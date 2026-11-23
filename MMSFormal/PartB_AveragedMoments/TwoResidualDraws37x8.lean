import MMSFormal.Part05StartingInterval.PolynomialBounds.OneMarkEightExpectation
import MMSFormal.Part03Sampling.Conditioning.TwoMarkPopulation
import MMSFormal.PartC_ExactVerification.TwoMark.TwoMarkCell

/-! Appendix B.4: the unmarked octic at (37,8), its two independent draws,
and the reduction to scalar polynomials at their midpoint. -/
namespace MMSFormal.Edition24.Pair37
open Finset MMS.Sampling MMS37.Population
open MMSFormal MMSFormal.MomentEight MMSFormal.TwoMark.Archive
open Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour
noncomputable section

private def scale : ℕ := 266636455065981
private def coeffs : List ℤ := [0, 141385646808000, 172976591254800, -22674068491900, -73989562778001, -1038479564484, 11604972348446, 317273266920, -611264489400]

private theorem indicator (x : ℝ) :
    value coeffs x ≤ (scale:ℝ) * (if 0 ≤ x then 1 else 0) := by
  by_cases sign : 0 ≤ x
  · rw [if_pos sign,mul_one]
    have h : 0 ≤ (x-3)^2*(5*x-7)^2*
        (24450579576*x^4+202474169592*x^3+638825709442*x^2+946215898924*x+604617811941) := by positivity
    norm_num [value,coeffs,scale,List.foldr]
    linarith only [h]
  · rw [if_neg sign,mul_zero]
    have hn : 0 ≤ -x := by linarith
    have h : 0 ≤ (-x)*(2*x+5)^2*(3*x+4)^2*
        (16979569150*(-x)^3+138989843120*(-x)^2+380525991009*(-x)+353464117020) := by positivity
    norm_num [value,coeffs,List.foldr]
    linarith only [h]

-- In order: the coefficients of Q−8/37, L, N, and R, all on one scale.
private def denom : ℕ := 111585697347765962345104080
private def qNum : List ℤ := [3141582388633477990378929, -442503520187917891165260, -10657897221638449109254428, -1268026556854027595670000, 8898148388474101079508800, 62831388518977980879360, -1252186761466167414883200]
private def lNum : List ℤ := [6455544434146816515894852, -4029607193328382213242000, 14159254724107808762812800, 628313885189779808793600, -18782801421992511223248000]
private def nNum : List ℤ := [-2622453460592907869483200, 314156942594889904396800, -18782801421992511223248000]
private def rNum : List ℤ := [-1252186761466167414883200]

private def polynomial (c : List ℤ) (z : ℝ) := value c z / denom

private theorem shift_zero (cs : List ℤ) {i : ℕ} (hi : i < cs.length) :
    shiftCoeff cs 0 i = ((cs.getD i 0 : ℤ):ℝ) := by
  unfold shiftCoeff
  rw [sum_eq_single i]
  · simp
  · intro b _ h
    split_ifs with hb
    · simp [zero_pow (show b-i ≠ 0 by omega)]
    · rfl
  · exact fun h => (h (mem_range.mpr hi)).elim

/-- The two-draw sampling formula specialized at its exact population energy. -/
private theorem kernel_identity (x y : ℝ) :
    OneMark.polyKernel 37 8 coeffs 0 (333/58) x y =
      scale*((8:ℝ)/37 + polynomial qNum ((x+y)/2) +
      ((x-y)^2/4)*(polynomial lNum ((x+y)/2) + ((x-y)^2/4)*
        (polynomial nNum ((x+y)/2) + ((x-y)^2/4)*polynomial rNum ((x+y)/2)))) := by
  have h0 : shapeTerms 37 8 0 = [([], 1)] := by decide +kernel
  have h1 : shapeTerms 37 8 1 = [] := by decide +kernel
  have h2 : shapeTerms 37 8 2 = [([2], 58/333)] := by decide +kernel
  have h3 : shapeTerms 37 8 3 = [([3], 58/555)] := by decide +kernel
  have h4 : shapeTerms 37 8 4 = [([2, 2], 812/9435), ([4], 58/28305)] := by decide +kernel
  have h5 : shapeTerms 37 8 5 = [([2, 3], 11368/62271), ([5], (-2378/20757))] := by decide +kernel
  have h6 : shapeTerms 37 8 6 = [([2, 2, 2], 1827/27676), ([2, 4], 1421/41514), ([3, 3], 406/3663), ([6], (-580/3663))] := by decide +kernel
  have h7 : shapeTerms 37 8 7 = [([2, 2, 3], 268569/857956), ([2, 5], (-69629/189255)), ([3, 4], 49735/3860802), ([7], 88392/1072445)] := by decide +kernel
  have h8 : shapeTerms 37 8 8 = [([2, 2, 2, 2], 55419/857956), ([2, 2, 4], 63945/428978), ([2, 3, 3], 116522/214489), ([2, 6], (-7977494/9652005)), ([3, 5], (-1318688/1930401)), ([4, 4], (-133574/1930401)), ([8], 8229098/9652005)] := by decide +kernel
  unfold OneMark.polyKernel
  have sum_eq := sum_congr (s₁ := range coeffs.length) rfl (fun i hi =>
    congrArg (· * ((shapeTerms 37 8 i).map (fun e => (e.2:ℝ)*drawKernel e.1 (333/58) x y)).sum)
      (shift_zero coeffs (mem_range.mp hi)))
  rw [sum_eq]
  norm_num [coeffs,scale,polynomial,qNum,lNum,nNum,rNum,denom,value,List.foldr,
    Finset.sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7,h8,drawKernel,drawPowers,
    symPower,List.getD,List.getElem?_eq_getElem] <;> ring

private def exprPoly (cs : List ℤ) (z : Expr) : Expr :=
  cs.foldr (fun (c : ℤ) acc => rational (c:ℚ) + z*acc) 0 * rational (1/(denom:ℚ))

private theorem exprPoly_val (cs : List ℤ) (z : Expr) (w v y d : ℝ) :
    (exprPoly cs z).val w v y d = polynomial cs (z.val w v y d) := by
  have e (cs : List ℤ) :
      (cs.foldr (fun (c : ℤ) acc => rational (c:ℚ)+z*acc) (0:Expr)).val w v y d = value cs (z.val w v y d) := by
    induction cs with
    | nil => norm_num [Expr.val,value]
    | cons c cs ih =>
      change (rational (c:ℚ)).val w v y d + z.val w v y d * _ = (c:ℝ) + z.val w v y d * _
      rw [rational_val,Rat.cast_intCast,ih]
      rfl
  change _ * (rational (1/(denom:ℚ))).val w v y d = _
  rw [e,rational_val,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  unfold polynomial
  ring

-- Each test is univariate. The four tests bound Q, the sign of N,
-- and the minimum of L+t*N+t²*R at the two upper bounds for t.
private structure Test where
  cq : ℚ := 0
  cl : ℚ := 0
  cn : ℚ := 0
  cr : ℚ := 0
  offset : ℚ := 0

private def Test.val (b : Test) (z : ℝ) := b.cq * polynomial qNum z +
  b.cl * polynomial lNum z + b.cn * polynomial nNum z + b.cr * polynomial rNum z + b.offset

private def Test.expr (b : Test) (z : Expr) := rational b.cq*exprPoly qNum z +
  rational b.cl*exprPoly lNum z + rational b.cn*exprPoly nNum z +
  rational b.cr*exprPoly rNum z + rational b.offset

private theorem Test.onInterval (b : Test) (lo hi : ℚ)
    (pass : ((TwoMark.Box.mk lo hi 0 0 0 0 0 0).circuit (fun z _ _ _ => b.expr z)).packedPass = true)
    {z : ℝ} (hz : (lo:ℝ) ≤ z ∧ z ≤ hi) : 0 ≤ b.val z := by
  apply TwoMark.Box.nonneg _ (fun z _ _ _ => b.expr z) (fun z _ _ _ => b.val z) _ pass hz
    (t := 0) (M := 0) (D := 0) (by norm_num) (by norm_num) (by norm_num)
  intro Z _ _ _ x v y d
  change (rational b.cq).val x v y d * _ + (rational b.cl).val x v y d * _ +
    (rational b.cn).val x v y d * _ + (rational b.cr).val x v y d * _ + (rational b.offset).val x v y d = _
  simp only [Test.val,rational_val,exprPoly_val]

private def base : Test := { cq := 1, offset := -11/5000 }
private def sign : Test := { cn := -1 }
private def edge : Test := { cl := 1, cn := 9/100, cr := (9/100)^2, offset := 11/450 }
private def interior : Test := { cl := 1, cn := 16/25, cr := (16/25)^2 }

private theorem midpoint_bound (x y : ℝ) (hx : -11/10 ≤ x ∧ x ≤ 1/2)
    (hy : -11/10 ≤ y ∧ y ≤ 1/2) :
    (scale:ℝ)*(8/37) ≤ OneMark.polyKernel 37 8 coeffs 0 (333/58) x y := by
  let z := (x+y)/2
  let t := (x-y)^2/4
  have hz : -11/10 ≤ z ∧ z ≤ 1/2 := by dsimp [z]; constructor <;> linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have tsq {u : ℝ} (h1 : x-y ≤ u) (h2 : y-x ≤ u) : t ≤ u^2/4 := by
    dsimp [t]; nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have maxT : t ≤ 16/25 := by
    have := tsq (u := 8/5) (by linarith) (by linarith)
    linarith
  have qb : 0 ≤ base.val z := by
    rcases le_total z (-7/10) with left | right
    · exact base.onInterval (-11/10) (-7/10) (by decide +kernel) (by norm_num; constructor <;> linarith [hz.1,left])
    rcases le_total z (-3/10) with low | high
    · exact base.onInterval (-7/10) (-3/10) (by decide +kernel) (by norm_num; constructor <;> linarith [right,low])
    exact base.onInterval (-3/10) (1/2) (by decide +kernel) (by norm_num; constructor <;> linarith [high,hz.2])
  have nb : 0 ≤ sign.val z := by
    rcases le_total z (-3/10) with left | right
    · exact sign.onInterval (-11/10) (-3/10) (by decide +kernel) (by norm_num; constructor <;> linarith [hz.1,left])
    rcases le_total z (1/10) with low | high
    · exact sign.onInterval (-3/10) (1/10) (by decide +kernel) (by norm_num; constructor <;> linarith [right,low])
    exact sign.onInterval (1/10) (1/2) (by decide +kernel) (by norm_num; constructor <;> linarith [high,hz.2])
  norm_num [base,sign,Test.val] at qb nb
  have nr : polynomial rNum z ≤ 0 := by norm_num [polynomial,value,rNum,denom,List.foldr]
  have decrease {T : ℝ} (htT : t ≤ T) : polynomial lNum z + T*polynomial nNum z + T^2*polynomial rNum z ≤
      polynomial lNum z + t*(polynomial nNum z + t*polynomial rNum z) := by
    have s := pow_le_pow_left₀ ht htT 2
    linarith only [mul_le_mul_of_nonpos_right htT nb,mul_le_mul_of_nonpos_right s nr]
  have core : 0 ≤ polynomial qNum z + t*(polynomial lNum z + t*(polynomial nNum z+t*polynomial rNum z)) := by
    rcases le_total z (-4/5) with left | right
    · have ht9 : t ≤ 9/100 := by
        have hl : x+y ≤ -8/5 := by dsimp [z] at left; linarith
        have := tsq (u := 3/5) (by linarith) (by linarith)
        linarith
      have e := edge.onInterval (-11/10) (-4/5) (by decide +kernel) (z := z) (by norm_num; constructor <;> linarith [hz.1,left])
      norm_num [edge,Test.val] at e
      have bound : -(11/450) ≤ polynomial lNum z + t*(polynomial nNum z+t*polynomial rNum z) := by
        linarith only [e,decrease ht9]
      linarith only [mul_le_mul_of_nonneg_left bound ht,ht9,qb]
    · have e := interior.onInterval (-4/5) (1/2) (by decide +kernel) (z := z)
          (by norm_num; constructor <;> linarith [right,hz.2])
      norm_num [interior,Test.val] at e
      have bound : 0 ≤ polynomial lNum z + t*(polynomial nNum z+t*polynomial rNum z) := by
        linarith only [e,decrease maxT]
      linarith only [mul_nonneg ht bound,qb]
  rw [kernel_identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 8/37 ≤ 8/37 + polynomial qNum z + t*(polynomial lNum z+t*(polynomial nNum z+t*polynomial rNum z))
  linarith only [core]

/-- Every population in the unmarked rectangle satisfies the claimed win rate.
The proof uses the two actual square-weighted draws, including identical labels. -/
theorem population {α : Type*} [DecidableEq α] (P : TwoMark.Population α 37 8)
    (hM : P.M ≤ 1/2) (hD : P.D ≤ 11/10) : (8:ℝ)/37 ≤ P.F := by
  have H := P.unitVariance
  rw [P.size] at H
  norm_num [varianceCoeff] at H
  have energy : powerSum P.x P.s 2 = 333/58 := by change (∑ i ∈ P.s, P.x i ^ 2) = _; linarith
  let L := drawLaw P.s P.x P.nonempty energy
  have support (i : α) (hi : i ∈ P.s) : -11/10 ≤ P.x i ∧ P.x i ≤ 1/2 := by
    have e : -P.D ≤ P.x i := by simpa only [TwoMark.Population.D,neg_neg] using inf'_le P.x hi
    exact ⟨by linarith,(le_sup' P.x hi).trans hM⟩
  have lower := L.le_expect (f := OneMark.polyKernel P.s.card 8 coeffs 0 (333/58))
    (fun i hi j hj => by rw [P.size]; exact midpoint_bound _ _ (support i hi) (support j hj))
  have upper := OneMark.expect_polyKernel_le_branch L 8 coeffs 0 (scale:ℝ)
    (by rw [P.size]; decide) (by rw [P.size]; decide) (by decide) P.centered indicator
  rw [← success_eq_branchProb] at upper
  exact le_of_mul_le_mul_left (lower.trans upper) (by norm_num [scale])

end
end MMSFormal.Edition24.Pair37
