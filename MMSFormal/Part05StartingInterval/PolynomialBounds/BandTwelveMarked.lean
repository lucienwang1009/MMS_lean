import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveFactors
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveProbability
import MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkFormula

namespace MMSFormal.MomentTwelve.Band
open Finset MMS.Sampling TwoMark.Archive
open MomentEight (shapeCoeff)
open OneMark (mean energy)
open private physical_identities from MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkFormula
variable {R : Type*} [CommRing R]

def shift (cs : List ℤ) (l t : ℕ) (x W : R) :=
  ∑ i ∈ range cs.length, if l ≤ i then
    (cs.getD i 0:R) * (i.choose l:R) * x^(i-l) * W^(12-t-(i-l)) else 0
def markDen (p u : R) := (p*(1-p))^6 * (1-p*u)^12 * tailDen 0 1 p u

def markPiece (cs : List ℤ) (b : Bool) (p u y : R) (l : ℕ) (e : Shape) :=
  let A := p*(1-p)
  let W := 1-p*u
  let t := e.1.length
  let x := (if b then 1-p else -p)*y
  shift cs l t x W * A^(6-t) * (W^2-A*y^2)^t * weights e.2 1 (if b then 1 else 0) p u

def markBranch (cs : List ℤ) (b : Bool) (p u y : R) (draw : List ℕ → R) :=
  ∑ l ∈ range cs.length, ((shapes l).map (fun e => markPiece cs b p u y l e * draw e.1)).sum

def markPart (cs : Bool → List ℤ) (target p u y : R) (draw : List ℕ → R) :=
  (1-p)*markBranch (cs false) false p u y draw + p*markBranch (cs true) true p u y draw -
    markDen p u * target

private theorem shift_eq (cs : List ℤ) (hc : cs.length≤13) (l t : ℕ) (ht : 2*t ≤ l) (a W : ℝ) :
    shift cs l t (a*W) W = shiftCoeff cs a l * W^(12-t) := by
  unfold shift shiftCoeff
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi12 : i≤12 := by have := mem_range.mp hi; omega
  by_cases hl : l ≤ i
  · have he : i-l+(12-t-(i-l))=12-t := by omega
    simp only [if_pos hl,mul_pow]
    calc
      _ = ((cs.getD i 0:ℤ):ℝ)*i.choose l*a^(i-l) * (W^(i-l)*W^(12-t-(i-l))) := by ring
      _ = _ := by rw [←pow_add,he]
  · simp [hl]

theorem mark_den_pos (n k : ℕ) (hn : 13≤n) (hk : 0<k) (hkn : k<n) :
    0 < markDen ((k:ℝ)/n) (1/(k:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0<1-(k:ℝ)/n := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hkn))
  have hpu : (k:ℝ)/n*(1/(k:ℝ))=1/n := by field_simp
  have hw : 0<1-(k:ℝ)/n*(1/(k:ℝ)) := by
    rw [hpu]
    exact sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast (show 1<n by omega)))
  exact mul_pos (mul_pos (pow_pos (mul_pos (div_pos hk' hn') hp) _) (pow_pos hw _)) (tail_pos n k 1 hn hk)

private theorem mark_piece_eq (n k : ℕ) (hn : 13≤n) (hk : 8≤k) (hkn : k<n)
    (cs : List ℤ) (hc : cs.length≤13) (b : Bool) (y : ℝ) (z : Fin 4 → ℝ)
    (l : ℕ) (hl : l≤12) (e : Shape) (hs : e ∈ shapes l) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    markPiece cs b p u y l e * sym e.1 z =
      markDen p u * (shiftCoeff cs (mean n k y b) l *
       (shapeCoeff (n-1) (if b then k-1 else k) e.2:ℝ) * drawKernel e.1 (energy n k y) z) := by
  let p : ℝ := k/n
  let u : ℝ := 1/k
  let W := 1-p*u
  let A := p*(1-p)
  let a := mean n k y b
  let H := energy n k y
  let t := e.1.length
  have ht := (shape_bounds hl hs).1
  have h6 : t≤6 := by dsimp [t]; omega
  have h12 : t≤12 := by omega
  obtain ⟨ha,hH⟩ := physical_identities n k (by omega) hk hkn y
  change W^2-A*y^2 = H*(A*W) at hH
  have hx : (if b then 1-p else -p)*y = a*W := ha b
  have hwt := weight_eq n k 1 (if b then 1 else 0) hn (by omega)
    (by cases b <;> simp <;> omega) e.2 (shape_bounds hl hs).2
  have kb : k-(if b then 1 else 0) = (if b then k-1 else k) := by cases b <;> simp
  dsimp only at hwt
  rw [kb] at hwt
  change weights e.2 1 (if b then 1 else 0) p u = (shapeCoeff (n-1) (if b then k-1 else k) e.2:ℝ)*tailDen 0 1 p u at hwt
  change shift cs l t ((if b then 1-p else -p)*y) W * A^(6-t) * (W^2-A*y^2)^t *
    weights e.2 1 (if b then 1 else 0) p u * sym e.1 z =
    (A^6*W^12*tailDen 0 1 p u) * (shiftCoeff cs a l *
      (shapeCoeff (n-1) (if b then k-1 else k) e.2:ℝ) * (H^t * sym e.1 z))
  rw [hx,shift_eq cs hc l t ht,hH,hwt]
  have hA : A^(6-t)*A^t=A^6 := by rw [←pow_add,Nat.sub_add_cancel h6]
  have hW : W^(12-t)*W^t=W^12 := by rw [←pow_add,Nat.sub_add_cancel h12]
  rw [show (H*(A*W))^t=H^t*(A^t*W^t) by simp only [mul_pow],←hA,←hW]
  ring

private theorem mark_branch_eq (n k : ℕ) (hn : 13≤n) (hk : 8≤k) (hkn : k<n)
    (cs : List ℤ) (hc : cs.length≤13) (b : Bool) (y : ℝ) (z : Fin 4 → ℝ) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    markBranch cs b p u y (fun sh => sym sh z) = markDen p u *
      polyKernel (n-1) (if b then k-1 else k) cs (mean n k y b) (energy n k y) z := by
  dsimp only
  let p : ℝ := k/n
  let u : ℝ := 1/k
  let s := if b then k-1 else k
  let ker (e : Shape) := (shapeCoeff (n-1) s e.2:ℝ)*drawKernel e.1 (energy n k y) z
  unfold markBranch polyKernel
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  have h12 : l≤12 := by have := mem_range.mp hl; omega
  let c := markDen p u * shiftCoeff cs (mean n k y b) l
  calc
    _ = ((shapes l).map (fun e => c*ker e)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      rw [mark_piece_eq n k hn hk hkn cs hc b y z l h12 e he]
      dsimp only [c,ker,s,p,u]
      ring
    _ = c*((shapes l).map ker).sum := List.sum_map_mul_left ..
    _ = _ := by simp only [shapeTerms,shapes,List.map_map,Function.comp_def,c,ker,p,u,s]; ring

theorem mark_score (n k : ℕ) (hn : 13≤n) (hk : 8≤k) (hkn : k<n)
    (cs : Bool → List ℤ) (hc : ∀ b, (cs b).length≤13) (target y : ℝ) (z : Fin 4 → ℝ)
    (hp : 0≤markPart cs target ((k:ℝ)/n) (1/(k:ℝ)) y (fun s => sym s z)) :
    target ≤ (1-(k:ℝ)/n)*polyKernel (n-1) k (cs false) (mean n k y false) (energy n k y) z +
      ((k:ℝ)/n)*polyKernel (n-1) (k-1) (cs true) (mean n k y true) (energy n k y) z := by
  unfold markPart at hp
  rw [mark_branch_eq n k hn hk hkn _ (hc false) false,mark_branch_eq n k hn hk hkn _ (hc true) true] at hp
  let den := markDen ((k:ℝ)/n) (1/(k:ℝ))
  simp only [Bool.false_eq_true,if_false,if_true] at hp
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mark_den_pos n k hn (by omega) hkn)
  dsimp only [den]
  linear_combination hp

end MMSFormal.MomentTwelve.Band
