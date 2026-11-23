import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBasis
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLinear

namespace MMSFormal.OneMark.Continuous
open Finset Certificates.SignPolynomial Certificates.LargeRoot Certificates.LowerFour

/-- Parameters of the packed coefficient comparison. Each check verifies
the actual degrees and coefficient bound before accepting the sign bits. -/
def controlBounds : Linear.Bounds := ⟨600,26,21,9,1⟩

def chartBasis (r : Row) (b : Params) :=
  basis r (TwoMark.axis b.pLo b.pHi 0) (TwoMark.axis b.uLo b.uHi 1) (TwoMark.axis b.yLo b.yHi 2)

def fastPrepare (r : Row) (b : Params) := Linear.prepare controlBounds ((chartBasis r b).map Prod.snd)

def commonDen (draw : List ℕ → ℚ) : List BasisTerm → ℕ
  | [] => 1
  | a::as => Nat.lcm (a.weight draw).den (commonDen draw as)

private theorem common_pos (draw : List ℕ → ℚ) (ts : List BasisTerm) : 0 < commonDen draw ts := by
  induction ts with
  | nil => exact Nat.zero_lt_one
  | cons a t ih => exact Nat.lcm_pos (a.weight draw).den_pos ih

private theorem den_dvd (draw : List ℕ → ℚ) {ts : List BasisTerm} {t : BasisTerm}
    (ht : t ∈ ts) : (t.weight draw).den ∣ commonDen draw ts := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

def scaledWeight (q : ℚ) (N : ℕ) : ℤ := q.num * (N/q.den : ℕ)

private theorem scaledWeight_cast (q : ℚ) (N : ℕ) (dv : q.den ∣ N) :
    (scaledWeight q N : ℝ) = N*(q:ℝ) := by
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have he : ((N/q.den:ℕ):ℝ)*(q.den:ℝ) = N := by exact_mod_cast Nat.div_mul_cancel dv
  rw [Rat.cast_def, scaledWeight, Int.cast_mul,Int.cast_natCast]
  field_simp
  linear_combination (q.num:ℝ)*he

def integerWeights (r : Row) (b : Params) (draw : List ℕ → ℚ) :=
  let ts := chartBasis r b
  let N := commonDen draw ts
  ts.map (fun t => scaledWeight (t.weight draw) N)

private theorem eval_scaled (x v z w : ℝ) (draw : List ℕ → ℚ) (N : ℕ)
    (ts : List BasisTerm) (hd : ∀ t ∈ ts, (t.weight draw).den ∣ N) :
    Linear.evalSum (ts.map Prod.snd) (ts.map fun t => scaledWeight (t.weight draw) N) x v z w =
    N * (ts.map (BasisTerm.realValue x v z w draw)).sum := by
  induction ts with
  | nil => simp [Linear.evalSum]
  | cons t ts ih =>
    change (scaledWeight (t.weight draw) N : ℝ)*t.2.val x v z w +
      Linear.evalSum (ts.map Prod.snd) (ts.map fun a => scaledWeight (a.weight draw) N) x v z w = _
    rw [scaledWeight_cast _ _ (hd t (.head _)),ih (fun a h => hd a (.tail _ h))]
    simp only [List.map_cons,List.sum_cons,BasisTerm.realValue]
    ring

private theorem chartAxisVal (lo hi : ℚ) (i : Fin 4) (x v z d : ℝ) :
    (TwoMark.axis lo hi i).val x v z d = (lo:ℝ)+![x,v,z,d] i*((hi:ℝ)-lo) := by
  unfold TwoMark.axis
  split
  · rename_i h; subst hi; simp [rational_val]
  · change (rational lo).val x v z d + ![x,v,z,d] i * (rational (hi-lo)).val x v z d = _
    simp only [rational_val,Rat.cast_sub]

theorem fast_nonneg (r : Row) (b : Params) (draw : List ℕ → ℚ)
    (ok : Linear.check (fastPrepare r b) (integerWeights r b draw) = true)
    {p u y : ℝ} (hp : (b.pLo:ℝ) ≤ p ∧ p ≤ b.pHi) (hu : (b.uLo:ℝ) ≤ u ∧ u ≤ b.uHi)
    (hy : (b.yLo:ℝ) ≤ y ∧ y ≤ b.yHi) :
    0 ≤ functionPart r.polys (10^10) p u y (fun sh => (draw sh:ℝ)) := by
  obtain ⟨x,hx,hx',ex⟩ := exists_unit_parameter hp.1 hp.2
  obtain ⟨v,hv,hv',ev⟩ := exists_unit_parameter hu.1 hu.2
  obtain ⟨z,hz,hz',ez⟩ := exists_unit_parameter hy.1 hy.2
  have h := Linear.nonneg controlBounds _ _ ok ⟨hx,hx'⟩ ⟨hv,hv'⟩ ⟨hz,hz'⟩ (d := 0) (by norm_num)
  change 0 ≤ Linear.evalSum ((chartBasis r b).map Prod.snd) (integerWeights r b draw) x v z 0 at h
  rw [integerWeights,eval_scaled _ _ _ _ draw _ _ (fun _ hi => den_dvd draw hi)] at h
  have hden : (0:ℝ) < commonDen draw (chartBasis r b) := by exact_mod_cast common_pos draw _
  have lower := nonneg_of_mul_nonneg_right h hden
  simp only [chartBasis,basis_eval,chartAxisVal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_fin_one] at lower
  change 0 ≤ functionPart r.polys (10^10) ((b.pLo:ℝ)+x*(b.pHi-b.pLo)) ((b.uLo:ℝ)+v*(b.uHi-b.uLo))
    ((b.yLo:ℝ)+z*(b.yHi-b.yLo)) (fun sh => (draw sh:ℝ)) at lower
  simpa only [←ex,←ev,←ez] using lower

end MMSFormal.OneMark.Continuous
