import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveMarkedCircuit
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelvePacked

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein OneMark.Continuous
open private weighted_eval from MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveControl
open private chartAxisVal from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

def markBounds : Linear.Bounds := ⟨932,38,31,13,1⟩

def markChart (r : Archive.BandRow) :=
  let pair := r.mark.getD (0,0)
  markBasis r (TwoMark.axis r.pLo r.pHi 0) (TwoMark.axis 0 r.uHi 1) (TwoMark.axis pair.1 pair.2 2)

def checkMarked (r : Archive.BandRow) (q : DrawIndex) : Bool :=
  let ts := markChart r
  Linear.check (Linear.prepare markBounds (ts.map Prod.snd)) (integerWeights (drawGrid r.lo r.hi) q ts)

def markedPack (r : Archive.BandRow) := pack markBounds (markChart r) (drawGrid r.lo r.hi)

private theorem markChart_bounds (r : Archive.BandRow) (hc : ∀ b, (polys r b).length ≤ 13)
    (t : BasisTerm) (ht : t ∈ markChart r) {s : List ℕ} (hs : t.1 = some s) (i : Fin 4) : exponents s i ≤ 10 := by
  have branch (cs : List ℤ) (hcs : cs.length ≤ 13) (b : Bool) {p u y} (h : t ∈ branchBasis cs b p u y) :
      exponents s i ≤ 10 := by
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    cases hs
    exact exponent_bounds (by have := List.mem_range.mp hl; omega) e he i
  rcases List.mem_cons.mp ht with rfl | h
  · cases hs
  · rcases List.mem_append.mp h with left | right
    · exact branch _ (hc false) false left
    · exact branch _ (hc true) true right

theorem marked_control (r : Archive.BandRow) (hc : ∀ b, (polys r b).length ≤ 13)
    {p u y : ℝ} {a b : ℚ} (hs : r.mark = some (a,b)) (hp : (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi)
    (hu : 0 ≤ u ∧ u ≤ r.uHi) (hy : (a:ℝ) ≤ y ∧ y ≤ b) (q : DrawIndex) (ok : checkMarked r q = true) :
    0 ≤ markPart (polys r) (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u y
      (fun sh => (symControl (fun _ => r.lo) (fun _ => r.hi) q (exponents sh):ℝ)) := by
  obtain ⟨x,hx,ex⟩ := mix_interval hp
  obtain ⟨v,hv,ev⟩ := mix_interval (lo := 0) (hi := r.uHi) (by simpa using hu)
  obtain ⟨z,hz,ez⟩ := mix_interval hy
  have h := Linear.nonneg markBounds _ _ ok hx hv hz (d := 0) (by norm_num)
  change 0 ≤ Linear.evalSum ((markChart r).map Prod.snd) (integerWeights (drawGrid r.lo r.hi) q (markChart r)) x v z 0 at h
  rw [weighted_eval _ _ _ _ (fun t ht s hss => markChart_bounds r hc t ht hss)] at h
  have lower := nonneg_of_mul_nonneg_right h (unit_pos r.lo r.hi)
  dsimp only [markChart] at lower
  rw [hs] at lower
  simp only [Option.getD_some,markBasis_val,chartAxisVal,Matrix.cons_val_zero,Matrix.cons_val_two,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,ex,ez,ev] at lower
  change 0 ≤ markPart (polys r) (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u ((a:ℝ)+z*((b:ℝ)-a)) _ at lower
  rwa [ez] at lower

end MMSFormal.MomentTwelve.Band
