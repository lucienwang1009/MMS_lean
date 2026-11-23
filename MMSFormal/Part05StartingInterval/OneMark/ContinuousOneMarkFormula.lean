import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkPolynomial
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkChoose
import MMSFormal.Part05StartingInterval.PolynomialBounds.OneMarkEightProbability

namespace MMSFormal.OneMark.Continuous
open Finset MomentEight TwoMark.Archive MMS.Sampling

private theorem physical_identities (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n)
    (y : ℝ) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    let A := p*(1-p)
    let W := 1-p*u
    (∀ b : Bool, (if b then 1-p else -p)*y = mean n k y b * W) ∧
    W^2 - A*y^2 = energy n k y * (A*W) := by
  dsimp only
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hN1 : (n:ℝ)-1 ≠ 0 := by
    have h : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    linarith
  have hNK : (n:ℝ)-(k:ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hkn.ne))
  constructor
  · intro b
    cases b <;> simp only [mean,Bool.false_eq_true,if_false,if_true,zero_sub,
      Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 1≤k),Nat.cast_one] <;>
      field_simp <;> ring
  · unfold energy varianceCoeff
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    field_simp
    ring

theorem denominator_pos (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n) :
    0 < denominator ((k:ℝ)/n) (1/(k:ℝ)) := by
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let p : ℝ := k/n
  have hp : 0<p := div_pos hK hN
  have hq : 0<1-p := sub_pos.mpr ((div_lt_one hN).mpr (by exact_mod_cast hkn))
  have hu : p*(1/(k:ℝ)) = 1/n := by dsimp [p]; field_simp
  have hW : 0<1-p*(1/(k:ℝ)) := by
    rw [hu]; apply sub_pos.mpr; exact (div_lt_one hN).mpr (by exact_mod_cast (show 1<n by omega))
  have hprod : 0 < tailDen 0 p (1/(k:ℝ)) := by
    apply prod_pos
    intro i hi
    have hi8 : i<8 := by simpa using hi
    change 0 < 1-((0+i+1:ℕ):ℝ)*p*(1/(k:ℝ))
    rw [mul_assoc,hu,mul_one_div]
    apply sub_pos.mpr ((div_lt_one hN).mpr ?_)
    exact_mod_cast (show 0+i+1<n by omega)
  change 0 < 2 * (p*(1-p))^4 * (1-p*(1/(k:ℝ)))^8 * tailDen 0 p (1/(k:ℝ))
  positivity

private theorem shape_bounds {l : ℕ} (hl : l ≤ 8) {e : List ℕ × List (ℕ × ℤ)}
    (h : e ∈ shapes l) : 2*e.1.length ≤ l ∧ ∀ v ∈ e.2, v.1 ≤ 8 := by
  have table : ∀ j : Fin 9, (shapes j).all (fun e =>
      decide (2*e.1.length ≤ j.val) && e.2.all (fun v => decide (v.1≤8))) = true := by decide +kernel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (table ⟨l,by omega⟩) e h)
  exact ⟨of_decide_eq_true a,fun v hv => of_decide_eq_true (List.all_eq_true.mp b v hv)⟩

private theorem weight_eq (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n) (b : Bool)
    (xs : List (ℕ × ℤ)) (hx : ∀ v ∈ xs, v.1 ≤ 8) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    weightNum xs b p u = ((shapeCoeff (n-1) (if b then k-1 else k) xs : ℚ):ℝ) * tailDen 0 p u := by
  dsimp only
  let p : ℝ := k/n
  let u : ℝ := 1/k
  have term (j : ℕ) (hj : j≤8) :
      headNum j b p u * tailDen j p u =
      (((if b then k-1 else k).choose j : ℝ) / ((n-1).choose j : ℝ)) * tailDen 0 p u := by
    have pref := choose_ratio_clear n k j b hn hk hkn hj
    change _ * (∏ i ∈ range j, (1 - ((i+1:ℕ):ℝ)*p*u)) = headNum j b p u at pref
    have split : tailDen 0 p u = (∏ i ∈ range j, (1 - ((i+1:ℕ):ℝ)*p*u)) * tailDen j p u := by
      change (∏ i ∈ range 8, (1-((0+i+1:ℕ):ℝ)*p*u)) = _
      simp only [zero_add]
      conv_lhs => rw [show 8=j+(8-j) by omega,prod_range_add]
      rfl
    rw [← pref,split, mul_assoc]
  induction xs with
  | nil => simp [weightNum,shapeCoeff]
  | cons v vs ih =>
    obtain ⟨j,a⟩ := v
    have t := term j (hx _ List.mem_cons_self)
    have ih' := ih (fun v hv => hx _ (List.mem_cons_of_mem _ hv))
    simp only [weightNum,shapeCoeff,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,
      Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,add_mul] at ih' ⊢
    rw [ih']; change _ + _ = _ + _
    congr 1
    calc
      _ = (a:ℝ)*(headNum j b p u*tailDen j p u) := by ring
      _ = _ := by rw [t]; ring

private theorem shift_eq (cs : List ℤ) (hc : cs.length≤9) (l t : ℕ) (ht : 2*t ≤ l)
    (a W : ℝ) : shiftNum cs l t (a*W) W = shiftCoeff cs a l * W^(8-t) := by
  unfold shiftNum shiftCoeff
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi8 : i≤8 := by have := mem_range.mp hi; omega
  by_cases hl : l ≤ i
  · have he : i-l+(8-t-(i-l))=8-t := by omega
    simp only [if_pos hl,mul_pow]
    calc
      _ = ((cs.getD i 0:ℤ):ℝ)*i.choose l*a^(i-l) * (W^(i-l)*W^(8-t-(i-l))) := by ring
      _ = _ := by rw [←pow_add,he]
  · simp [hl]

private theorem sym_eq (sh : List ℕ) (H z w : ℝ) :
    2 * drawKernel sh H z w = H^sh.length * symNum sh z w := by
  simp only [drawKernel,symNum,symPower]
  ring

/-- Clearing the denominators of each individual power-sum shape preserves its
coefficient in the actual conditional probability polynomial. -/
private theorem piece_eq (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n)
    (cs : List ℤ) (hc : cs.length ≤ 9) (b : Bool) (y z w : ℝ)
    (l : ℕ) (hl : l ≤ 8) (e : List ℕ × List (ℕ × ℤ)) (hs : e ∈ shapes l) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    pieceWith cs b p u y (fun t => symNum t z w) l e =
      denominator p u * (shiftCoeff cs (mean n k y b) l *
       ((shapeCoeff (n-1) (if b then k-1 else k) e.2:ℚ):ℝ) *
       drawKernel e.1 (energy n k y) z w) := by
  let p : ℝ := k/n
  let u : ℝ := 1/k
  let W := 1-p*u
  let A := p*(1-p)
  let a := mean n k y b
  let H := energy n k y
  let t := e.1.length
  have ht := (shape_bounds hl hs).1
  have h4 : t≤4 := by dsimp [t]; omega
  have ht8 : t≤8 := by omega
  obtain ⟨ha,hH⟩ := physical_identities n k hn hk hkn y
  change W^2 - A*y^2 = H*(A*W) at hH
  have hx : (if b then 1-p else -p)*y = a*W := ha b
  change shiftNum cs l t ((if b then 1-p else -p)*y) W * A^(4-t) * (W^2-A*y^2)^t *
    symNum e.1 z w * weightNum e.2 b p u =
    (2*A^4*W^8*tailDen 0 p u) *
      (shiftCoeff cs a l * ((shapeCoeff (n-1) (if b then k-1 else k) e.2:ℚ):ℝ) *
       drawKernel e.1 H z w)
  rw [hx,shift_eq cs hc l t ht,hH,weight_eq n k hn hk hkn b e.2 (shape_bounds hl hs).2]
  have hA : A^(4-t)*A^t=A^4 := by rw [← pow_add,Nat.sub_add_cancel h4]
  have hW : W^(8-t)*W^t=W^8 := by rw [← pow_add,Nat.sub_add_cancel ht8]
  rw [show (H*(A*W))^t = H^t*(A^t*W^t) by simp only [mul_pow]]
  generalize ((shapeCoeff (n-1) (if b then k-1 else k) e.2:ℚ):ℝ) = coeff
  generalize tailDen 0 p u = den
  let factor := shiftCoeff cs a l * coeff * den
  calc
    _ = factor * (A^(4-t)*A^t) * (W^(8-t)*W^t) * (H^t*symNum e.1 z w) := by dsimp [factor]; ring
    _ = _ := by rw [hA,hW,←sym_eq]; dsimp [factor]; ring

private theorem sum_scale {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map (fun a => c * f a)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,mul_add]

private theorem branch_eq (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n)
    (cs : List ℤ) (hc : cs.length ≤ 9) (b : Bool) (y z w : ℝ) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    branchWith cs b p u y (fun t => symNum t z w) = denominator p u *
      polyKernel (n-1) (if b then k-1 else k) cs (mean n k y b) (energy n k y) z w := by
  dsimp only
  let p : ℝ := k/n
  let u : ℝ := 1/k
  let s := if b then k-1 else k
  let ker := fun (e : List ℕ × List (ℕ × ℤ)) =>
    (shapeCoeff (n-1) s e.2:ℝ)*drawKernel e.1 (energy n k y) z w
  unfold branchWith polyKernel
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  have h8 : l ≤ 8 := by have := mem_range.mp hl; omega
  let c := denominator p u * shiftCoeff cs (mean n k y b) l
  calc
    _ = ((shapes l).map (fun e => c*ker e)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro e hs
      rw [piece_eq n k hn hk hkn cs hc b y z w l h8 e hs]
      dsimp only [c,ker,s,p,u]; ring
    _ = c * ((shapes l).map ker).sum := sum_scale _ _ _
    _ = _ := by
      simp only [shapeTerms,shapes,List.map_map,Function.comp_def,c,ker,p,u,s]
      ring

/-- The exact five-variable polynomial is the actual two-branch score minus
the target, times a common positive denominator on all finite populations. -/
theorem cleared_eq (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n)
    (cs : Bool → List ℤ) (hc : ∀ b, (cs b).length ≤ 9) (scale : ℤ) (y z w : ℝ) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    cleared cs scale p u y z w = denominator p u *
      ((1-p)*polyKernel (n-1) k (cs false) (mean n k y false) (energy n k y) z w +
       p*polyKernel (n-1) (k-1) (cs true) (mean n k y true) (energy n k y) z w -
       p*(scale:ℝ)) := by
  dsimp only
  unfold cleared functionPart
  rw [branch_eq n k hn hk hkn _ (hc false) false,branch_eq n k hn hk hkn _ (hc true) true]
  simp only [Bool.false_eq_true,if_false,if_true]
  ring

theorem score_of_cleared (n k : ℕ) (hn : 9 ≤ n) (hk : 8 ≤ k) (hkn : k < n)
    (cs : Bool → List ℤ) (hc : ∀ b, (cs b).length ≤ 9) (scale : ℤ) (y z w : ℝ)
    (pass : 0 ≤ cleared cs scale ((k:ℝ)/n) (1/(k:ℝ)) y z w) :
    ((k:ℝ)/n) * (scale:ℝ) ≤
      (1-(k:ℝ)/n)*polyKernel (n-1) k (cs false) (mean n k y false) (energy n k y) z w +
      ((k:ℝ)/n)*polyKernel (n-1) (k-1) (cs true) (mean n k y true) (energy n k y) z w := by
  rw [cleared_eq n k hn hk hkn cs hc scale] at pass
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pass (denominator_pos n k hn hk hkn))

end MMSFormal.OneMark.Continuous
