import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

namespace MMSFormal.OneMark.Continuous
open Finset TwoMark.Archive

/-- Bernstein coefficient of the a-th monomial on [lo,hi], elevated to degree six. -/
def powerControl (lo hi : ℚ) (i : Fin 7) (a : ℕ) : ℚ :=
  ∑ h ∈ range (a+1), (a.choose h:ℚ) * lo^(a-h) * (hi-lo)^h *
    ((i.val.choose h:ℚ) / (6:ℕ).choose h)

def drawControl (zLo zHi wLo wHi : ℚ) (i j : Fin 7) (sh : List ℕ) : ℚ :=
  let g := drawPowers sh
  let a := g.getD 0 0
  let b := g.getD 1 0
  powerControl zLo zHi i a * powerControl wLo wHi j b +
    powerControl zLo zHi i b * powerControl wLo wHi j a

private noncomputable def basis (v : ℝ) (i : Fin 7) : ℝ :=
  ((6:ℕ).choose i:ℝ) * v^i.val * (1-v)^(6-i.val)

set_option maxHeartbeats 2000000 in
private theorem unitMoment (t : ℝ) (a : ℕ) (ha : a ≤ 6) :
    ∑ i : Fin 7, basis t i * (((i.val.choose a:ℚ) / (6:ℕ).choose a : ℚ):ℝ) = t^a := by
  interval_cases a <;> norm_num [Fin.sum_univ_succ,basis,Nat.choose] <;> ring

private theorem total_basis (t : ℝ) : ∑ i : Fin 7, basis t i = 1 := by
  simpa using unitMoment t 0 (by decide)

private theorem basis_nonneg (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (i : Fin 7) : 0 ≤ basis t i := by
  unfold basis
  have ht' : 0 ≤ 1-t := by linarith [ht.2]
  have := ht.1
  positivity

private theorem power_recover (lo hi : ℚ) (t : ℝ) (a : ℕ) (ha : a ≤ 6) :
    ∑ i : Fin 7, basis t i * (powerControl lo hi i a:ℝ) =
      ((lo:ℝ) + t*((hi:ℝ)-lo))^a := by
  unfold powerControl
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm,show (lo:ℝ)+t*((hi:ℝ)-lo)=t*((hi:ℝ)-lo)+(lo:ℝ) by ring,add_pow]
  apply sum_congr rfl
  intro h hh
  have hh' : h ≤ 6 := by have := mem_range.mp hh; omega
  have unit := unitMoment t h hh'
  push_cast at unit
  calc
    _ = ((a.choose h:ℝ) * (lo:ℝ)^(a-h) * ((hi:ℝ)-lo)^h) *
        ∑ i : Fin 7, basis t i * ((i.val.choose h:ℝ)/((6:ℕ).choose h:ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by rw [unit,mul_pow]; ring

private theorem mix_interval {lo hi : ℚ} {x : ℝ} (hx : (lo:ℝ) ≤ x ∧ x ≤ hi) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (lo:ℝ)+t*((hi:ℝ)-lo) = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with eq | lt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [hx.1,hx.2]⟩
  · have pos : 0 < (hi:ℝ)-lo := sub_pos.mpr lt
    refine ⟨(x-lo)/((hi:ℝ)-lo),⟨div_nonneg (sub_nonneg.mpr hx.1) pos.le,
      (div_le_one pos).mpr (by linarith [hx.2])⟩,?_⟩
    rw [div_mul_cancel₀ _ pos.ne']; ring


private abbrev Index := Fin 7 × Fin 7

private theorem draw_recover (zLo zHi wLo wHi : ℚ) (t v : ℝ) (sh : List ℕ)
    (da : (drawPowers sh).getD 0 0 ≤ 6) (db : (drawPowers sh).getD 1 0 ≤ 6) :
    ∑ q : Index, (basis t q.1 * basis v q.2) *
      ((drawControl zLo zHi wLo wHi q.1 q.2 sh:ℚ):ℝ) =
    symNum sh ((zLo:ℝ)+t*((zHi:ℝ)-zLo)) ((wLo:ℝ)+v*((wHi:ℝ)-wLo)) := by
  let a := (drawPowers sh).getD 0 0
  let b := (drawPowers sh).getD 1 0
  have separate (d e : ℕ) : (∑ i : Fin 7, basis t i * (powerControl zLo zHi i d:ℝ)) *
      (∑ j : Fin 7, basis v j * (powerControl wLo wHi j e:ℝ)) =
      ∑ q : Index, (basis t q.1 * basis v q.2) *
        ((powerControl zLo zHi q.1 d:ℝ) * (powerControl wLo wHi q.2 e:ℝ)) := by
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl; intros; ring
  unfold drawControl symNum
  dsimp only
  push_cast
  simp_rw [mul_add]
  rw [sum_add_distrib,←separate,←separate,power_recover _ _ _ _ da,power_recover _ _ _ _ db,
    power_recover _ _ _ _ db,power_recover _ _ _ _ da]
  ring

private theorem list_mix {ι T : Type*} [Fintype ι] (A : ι → ℝ) (f : ι → T → ℝ) (xs : List T) :
    (xs.map (fun x => ∑ i, A i * f i x)).sum = ∑ i, A i * (xs.map (f i)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,sum_add_distrib]

private theorem draw_degrees {l : ℕ} (hl : l ≤ 8) {e : List ℕ × List (ℕ × ℤ)} (he : e ∈ shapes l) :
    (drawPowers e.1).getD 0 0 ≤ 6 ∧ (drawPowers e.1).getD 1 0 ≤ 6 := by
  have checks : ∀ d : Fin 9, (shapes d).all (fun t =>
    decide ((drawPowers t.1).getD 0 0 ≤ 6 ∧ (drawPowers t.1).getD 1 0 ≤ 6)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (checks ⟨l,by omega⟩) e he)

private theorem branch_mix {ι : Type*} [Fintype ι] (A : ι → ℝ) (actual : List ℕ → ℝ)
    (draw : ι → List ℕ → ℝ) (p u y : ℝ) (b : Bool) (cs : List ℤ) (degree : cs.length ≤ 9)
    (recover : ∀ l ≤ 8, ∀ e ∈ shapes l, ∑ i, A i * draw i e.1 = actual e.1) :
    branchWith cs b p u y actual = ∑ i, A i * branchWith cs b p u y (draw i) := by
  unfold branchWith
  calc
    _ = ∑ l ∈ range cs.length, ((shapes l).map
        (fun e => ∑ i, A i * pieceWith cs b p u y (draw i) l e)).sum := by
      apply sum_congr rfl
      intro l hl
      have ld : l ≤ 8 := by have := mem_range.mp hl; omega
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      dsimp only [pieceWith]
      rw [←recover l ld e he,mul_sum,sum_mul]
      apply sum_congr rfl; intros; ring
    _ = _ := by
      simp_rw [list_mix,mul_sum]
      rw [sum_comm]

/-- Global soundness of reducing the two centered-residual variables to all
degree-six Bernstein ordinates over their respective closed intervals. -/
theorem cleared_nonneg_of_controls (cs : Bool → List ℤ) (scale : ℤ) (p u y z w : ℝ)
    (zLo zHi wLo wHi : ℚ) (deg : ∀ b, (cs b).length ≤ 9)
    (hz : (zLo:ℝ) ≤ z ∧ z ≤ zHi) (hw : (wLo:ℝ) ≤ w ∧ w ≤ wHi)
    (hc : ∀ i j, 0 ≤ functionPart cs scale p u y (fun sh =>
      ((drawControl zLo zHi wLo wHi i j sh:ℚ):ℝ))) :
    0 ≤ cleared cs scale p u y z w := by
  classical
  obtain ⟨t,ht,zt⟩ := mix_interval hz
  obtain ⟨v,hv,wv⟩ := mix_interval hw
  let A := fun q : Index => basis t q.1 * basis v q.2
  let draw := fun (q : Index) (sh : List ℕ) => (drawControl zLo zHi wLo wHi q.1 q.2 sh:ℝ)
  have total : ∑ q, A q = 1 := by
    dsimp only [A]
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,total_basis,mul_one]
    exact total_basis _
  have recover (l : ℕ) (hl : l ≤ 8) (e) (he : e ∈ shapes l) :
      ∑ q, A q * draw q e.1 = symNum e.1 z w := by
    obtain ⟨da,db⟩ := draw_degrees hl he
    exact zt ▸ wv ▸ draw_recover zLo zHi wLo wHi t v e.1 da db
  have branch (b : Bool) := branch_mix A (fun sh => symNum sh z w) draw p u y b (cs b) (deg b) recover
  have bound : 0 ≤ ∑ q, A q * functionPart cs scale p u y (draw q) := by
    apply sum_nonneg
    exact fun q _ => mul_nonneg (mul_nonneg (basis_nonneg t ht q.1) (basis_nonneg v hv q.2)) (hc q.1 q.2)
  unfold cleared functionPart
  rw [branch false,branch true]
  apply le_trans bound (le_of_eq ?_)
  unfold functionPart
  calc
    _ = (1-p)*(∑ q, A q*branchWith (cs false) false p u y (draw q)) +
          p*(∑ q, A q*branchWith (cs true) true p u y (draw q)) -
          (∑ q, A q)*(denominator p u*p*(scale:ℝ)) := by
      rw [mul_sum,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intros; ring
    _ = _ := by rw [total,one_mul]

end MMSFormal.OneMark.Continuous
