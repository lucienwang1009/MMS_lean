import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveMarkedControl
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRecover
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveBatch

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein

private theorem branch_recover (lo hi : ℚ) (t : Fin 4 → ℝ) (cs : List ℤ) (hc : cs.length ≤ 13)
    (b : Bool) (p u y : ℝ) :
    ∑ q : DrawIndex, weight t q * markBranch cs b p u y (fun s =>
      (symControl (fun _ => lo) (fun _ => hi) q (exponents s):ℝ)) =
    markBranch cs b p u y (fun s => sym s (fun i => (lo:ℝ)+t i*((hi:ℝ)-lo))) := by
  unfold markBranch
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  exact recover_shapes lo hi t (markPiece cs b p u y l) (by have := mem_range.mp hl; omega)

theorem mark_on_box (r : Archive.BandRow) (hc : ∀ b, (polys r b).length ≤ 13) {p u y : ℝ}
    {a b : ℚ} (hs : r.mark = some (a,b)) (hp : (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi)
    (hu : 0 ≤ u ∧ u ≤ r.uHi) (hy : (a:ℝ) ≤ y ∧ y ≤ b) (z : Fin 4 → ℝ)
    (hz : ∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi) (pass : ∀ q, checkMarked r q = true) :
    0 ≤ markPart (polys r) (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u y (fun s => sym s z) := by
  choose t ht he using fun i => mix_interval (hz i)
  have branch (s : Bool) := branch_recover r.lo r.hi t (polys r s) (hc s) s p u y
  have ez : (fun i => (r.lo:ℝ)+t i*((r.hi:ℝ)-r.lo)) = z := funext he
  have recover (s : Bool) := by simpa only [ez] using branch s
  have lower := sum_nonneg (s := (univ:Finset DrawIndex)) fun q _ =>
    mul_nonneg (weight_nonneg ht q) (marked_control r hc hs hp hu hy q (pass q))
  unfold markPart at lower ⊢
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at lower
  simp_rw [mul_left_comm (weight t _) (1-p), mul_left_comm (weight t _) p] at lower
  rw [←mul_sum,←mul_sum,recover false,recover true,←sum_mul,weight_total,one_mul] at lower
  exact lower

open OneMark.Continuous
open private integerWeights_perm from MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveIndices

theorem marked_of_cache (r : Archive.BandRow) (p : Packed) (he : p=markedPack r)
    (passed : ∀ a, p.group a = true) (q : DrawIndex) : checkMarked r q = true := by
  let σ := Tuple.sort q
  let q' := q ∘ σ
  have hm : Monotone q' := Tuple.monotone_sort q
  have hb := List.all_eq_true.mp (passed (q' 0)) (q' 1) (List.mem_finRange _)
  have bc := List.all_eq_true.mp (Bool.or_eq_true_iff.mp hb |>.resolve_left
    (by simpa using not_lt_of_ge (hm (show (0:Fin 4) ≤ 1 by decide)))) (q' 2) (List.mem_finRange _)
  have cd := List.all_eq_true.mp (Bool.or_eq_true_iff.mp bc |>.resolve_left
    (by simpa using not_lt_of_ge (hm (show (1:Fin 4) ≤ 2 by decide)))) (q' 3) (List.mem_finRange _)
  have ok := (Bool.or_eq_true_iff.mp cd).resolve_left
    (by simpa using not_lt_of_ge (hm (show (2:Fin 4) ≤ 3 by decide)))
  have eq : ![q' 0,q' 1,q' 2,q' 3] = q' := by funext i; fin_cases i <;> rfl
  rw [eq,he,markedPack,pack_correct] at ok
  change Linear.check (Linear.prepare markBounds ((markChart r).map Prod.snd))
    (integerWeights (drawGrid r.lo r.hi) q (markChart r)) = true
  rw [←integerWeights_perm (drawGrid r.lo r.hi) q σ]
  exact ok

end MMSFormal.MomentTwelve.Band
