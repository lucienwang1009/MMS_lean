import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveControl

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein
open OneMark.Continuous (BasisTerm)

theorem recover_shapes (lo hi : ℚ) (t : Fin 4 → ℝ) (coeff : Shape → ℝ) {l : ℕ}
    (hl : l ≤ 12) :
    ∑ q : DrawIndex, weight t q * ((shapes l).map (fun e => coeff e *
      (symControl (fun _ => lo) (fun _ => hi) q (exponents e.1):ℝ))).sum =
    ((shapes l).map (fun e => coeff e * sym e.1 (fun i => (lo:ℝ)+t i*((hi:ℝ)-lo)))).sum := by
  let z := fun i => (lo:ℝ)+t i*((hi:ℝ)-lo)
  let ctrl := fun (q : DrawIndex) (sh : List ℕ) =>
    (symControl (fun _ => lo) (fun _ => hi) q (exponents sh):ℝ)
  have single (e : Shape) (hv : ∀ i, exponents e.1 i ≤ 10) :
      ∑ q : DrawIndex, weight t q * (coeff e * ctrl q e.1) =
        coeff e * sym e.1 z := by
    simp_rw [mul_left_comm (weight t _) (coeff e)]
    rw [←mul_sum]
    exact congrArg (coeff e * ·) (sym_recover (fun _ => lo) (fun _ => hi) t (exponents e.1) hv)
  have list (es : List Shape) (valid : ∀ e ∈ es, ∀ i, exponents e.1 i ≤ 10) :
      ∑ q : DrawIndex, weight t q * (es.map (fun e => coeff e * ctrl q e.1)).sum =
        (es.map (fun e => coeff e * sym e.1 z)).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
      rw [single e (valid _ (.head _)),ih (fun a ha => valid a (.tail _ ha))]
  exact list (shapes l) (fun e he i => exponent_bounds hl e he i)

private theorem zero_recover (lo hi : ℚ) (t : Fin 4 → ℝ) (p u target : ℝ)
    (cs : List ℤ) (hc : cs.length ≤ 13) :
    let z := fun i => (lo:ℝ)+t i*((hi:ℝ)-lo)
    ∑ q : DrawIndex, weight t q * zeroPart cs target p u
      (fun sh => (symControl (fun _ => lo) (fun _ => hi) q (exponents sh):ℝ)) =
      zeroPart cs target p u (fun sh => sym sh z) := by
  dsimp only
  unfold zeroPart
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [←sum_mul, weight_total,one_mul,sum_comm]
  apply congrArg (fun x => x-zeroDen p u * target)
  apply sum_congr rfl
  intro l hl
  simp_rw [mul_left_comm (weight t _) (cs.getD l 0:ℝ)]
  rw [←mul_sum]
  apply congrArg ((cs.getD l 0:ℝ) * ·)
  have h12 : l≤12 := by have := mem_range.mp hl; omega
  simpa only [mul_sub] using recover_shapes lo hi t (zeroPiece p u) h12

/-- All four residual coordinates range independently over the closed support. -/
theorem zero_on_box (r : Archive.BandRow) (hc : r.omitted.length ≤ 13) {p u : ℝ}
    (hp : (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi) (hu : 0 ≤ u ∧ u ≤ r.uHi) (z : Fin 4 → ℝ)
    (hz : ∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi)
    (pass : ∀ q, checkZero r q = true) :
    0 ≤ zeroPart r.omitted (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u (fun s => sym s z) := by
  choose t ht he using fun i => mix_interval (hz i)
  have mix := zero_recover r.lo r.hi t p u (p*(r.multiplier:ℝ)*(r.scale:ℝ)) _ hc
  dsimp only at mix
  rw [show (fun i => (r.lo:ℝ)+t i*((r.hi:ℝ)-r.lo))=z from funext he] at mix
  rw [←mix]
  exact sum_nonneg fun q _ => mul_nonneg (weight_nonneg ht q) (zero_control r hc hp hu q (pass q))

end MMSFormal.MomentTwelve.Band
