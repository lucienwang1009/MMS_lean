import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveFactors
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveProbability

namespace MMSFormal.MomentTwelve.Band
open Finset MMS.Sampling TwoMark.Archive
open MomentEight (shapeCoeff)
variable {R : Type*} [CommRing R]

def zeroDen (p u : R) := (p*(1-p))^6 * tailDen 0 0 p u

def zeroPiece (p u : R) (e : Shape) :=
  (p*(1-p))^(6-e.1.length)*(1-p*u)^e.1.length*weights e.2 0 0 p u

def zeroPart (cs : List ℤ) (target p u : R) (draw : List ℕ → R) : R :=
  (∑ l ∈ range cs.length, (cs.getD l 0:R) *
    ((shapes l).map (fun e => zeroPiece p u e * draw e.1)).sum) - zeroDen p u * target

theorem full_energy (n k : ℕ) (hn : 12≤n) (hk : 0<k) (hkn : k<n) (H : ℝ)
    (h : varianceCoeff n k * H = 1) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    1-p*u = (p*(1-p))*H := by
  dsimp only
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hK : 0<(k:ℝ) := by exact_mod_cast hk
  have h1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn1 : (n:ℝ)-1 ≠ 0 := (sub_pos.mpr h1).ne'
  rw [show (k:ℝ)/n * (1/(k:ℝ)) = 1/n by field_simp]
  unfold varianceCoeff at h
  field_simp at h ⊢
  linear_combination -h

private theorem shift_zero (cs : List ℤ) (l : ℕ) (hl : l ∈ range cs.length) :
    shiftCoeff cs 0 l = (cs.getD l 0:ℝ) := by
  unfold shiftCoeff
  rw [sum_eq_single_of_mem l hl]
  · simp
  · intro b hb hn
    by_cases h : l ≤ b
    · simp [h,show b-l ≠ 0 by omega]
    · simp [h]

private theorem sumFactor {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map (fun a => c * f a)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

/-- The zero-mark circuit equals the unshifted score on the actual population,
minus its target, times a strictly positive common denominator. -/
theorem zero_eq (n k : ℕ) (hn : 12≤n) (hk : 0<k) (hkn : k<n)
    (H : ℝ) (hH : varianceCoeff n k * H = 1)
    (cs : List ℤ) (hc : cs.length ≤ 13) (target : ℝ) (z : Fin 4 → ℝ) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    zeroPart cs target p u (fun sh => sym sh z) =
      zeroDen p u * (polyKernel n k cs 0 H z - target) := by
  let p : ℝ := k/n
  let u : ℝ := 1/k
  let A := p*(1-p)
  have hw : 1-p*u = A*H := full_energy n k hn hk hkn H hH
  change zeroPart cs target p u _ = _
  unfold zeroPart polyKernel
  rw [mul_sub,mul_sum]
  apply congrArg (fun t => t-zeroDen p u * target)
  apply sum_congr rfl
  intro l hl
  rw [shift_zero cs l hl]
  have h12 : l≤12 := by have := mem_range.mp hl; omega
  let phys (e : Shape) := (shapeCoeff n k e.2:ℝ)*drawKernel e.1 H z
  have coeff (e : Shape) (he : e ∈ shapes l) :
      zeroPiece p u e * sym e.1 z = zeroDen p u * phys e := by
    obtain ⟨ht,hj⟩ := shape_bounds h12 he
    have ht' : e.1.length ≤ 6 := by omega
    have hpow : A^(6-e.1.length) * A^e.1.length = A^6 := by rw [←pow_add,Nat.sub_add_cancel ht']
    have heq := weight_eq n k 0 0 hn hk (by omega) e.2 hj
    simp only [Nat.sub_zero] at heq
    change A^(6-e.1.length)*(1-p*u)^e.1.length*weights e.2 0 0 p u*sym e.1 z =
      (A^6*tailDen 0 0 p u) * ((shapeCoeff n k e.2:ℝ)*(H^e.1.length*sym e.1 z))
    change weights e.2 0 0 p u = (shapeCoeff n k e.2:ℝ)*tailDen 0 0 p u at heq
    rw [hw,show (A*H)^e.1.length = A^e.1.length*H^e.1.length by rw [mul_pow],heq,←hpow]
    ring
  calc
    _ = (cs.getD l 0:ℝ)*((shapes l).map (fun e => zeroDen p u * phys e)).sum := by
      congr 2
      exact List.map_congr_left coeff
    _ = _ := by
      rw [sumFactor]
      simp only [shapeTerms,shapes,phys,List.map_map,Function.comp_def,p,u]
      ring

theorem zero_score (n k : ℕ) (hn : 12≤n) (hk : 0<k) (hkn : k<n)
    (H : ℝ) (hH : varianceCoeff n k * H = 1) (cs : List ℤ) (hc : cs.length ≤ 13)
    (target : ℝ) (z : Fin 4 → ℝ)
    (hp : 0 ≤ zeroPart cs target ((k:ℝ)/n) (1/(k:ℝ)) (fun sh => sym sh z)) :
    target ≤ polyKernel n k cs 0 H z := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have h : 0<1-(k:ℝ)/n := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hkn))
  have tr := tail_pos n k 0 hn hk
  have hd : 0<zeroDen ((k:ℝ)/n) (1/(k:ℝ)) := mul_pos (pow_pos (mul_pos (div_pos hk' hn') h) _) tr
  rw [zero_eq n k hn hk hkn H hH cs hc target] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hd)

end MMSFormal.MomentTwelve.Band
