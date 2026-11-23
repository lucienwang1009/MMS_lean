import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveCircuit
import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveGrid

namespace MMSFormal.MomentTwelve.Band
open Finset Certificates.LargeRoot OneMark.Continuous Bernstein
open TwoMark.Archive (drawPowers)
open private chartAxisVal from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

def exponents (sh : List ℕ) (i : Fin 4) := (drawPowers sh).getD i.val 0

def integerWeights (g : DrawGrid) (q : DrawIndex) (ts : List BasisTerm) :=
  ts.map fun e => e.1.elim g.unit (fun s => g.sym q (exponents s))

def zeroChart (r : Archive.BandRow) := zeroBasis r (TwoMark.axis r.pLo r.pHi 0) (TwoMark.axis 0 r.uHi 1)

def zeroBounds : Linear.Bounds := ⟨900,26,19,1,1⟩

def checkZero (r : Archive.BandRow) (q : DrawIndex) : Bool :=
  let ts := zeroChart r
  Linear.check (Linear.prepare zeroBounds (ts.map Prod.snd)) (integerWeights (drawGrid r.lo r.hi) q ts)

theorem exponent_bounds {l : ℕ} (hl : l≤12) (e : Shape) (he : e ∈ shapes l) (i : Fin 4) :
    exponents e.1 i ≤ 10 := by
  have table : ∀ j : Fin 13, (shapes j).all (fun e => decide (∀ i, exponents e.1 i ≤ 10)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (table ⟨l,by omega⟩) e he) i

theorem zeroChart_bounds (r : Archive.BandRow) (hc : r.omitted.length ≤ 13)
    (t : BasisTerm) (ht : t ∈ zeroChart r) {s : List ℕ} (hs : t.1 = some s) (i : Fin 4) :
    exponents s i ≤ 10 := by
  rcases List.mem_cons.mp ht with rfl | h
  · cases hs
  · obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    cases hs
    exact exponent_bounds (by have := List.mem_range.mp hl; omega) e he i

private theorem weighted_eval (ts : List BasisTerm) (q : DrawIndex) (lo hi : ℚ)
    (valid : ∀ t ∈ ts, ∀ s, t.1 = some s → ∀ i, exponents s i ≤ 10) (x v z d : ℝ) :
    let g := drawGrid lo hi
    Linear.evalSum (ts.map Prod.snd) (integerWeights g q ts) x v z d = (g.unit:ℝ) *
      (ts.map (realTerm (fun sh => (symControl (fun _ => lo) (fun _ => hi) q (exponents sh):ℝ)) x v z d)).sum := by
  induction ts with
  | nil => simp [Linear.evalSum,integerWeights]
  | cons t ts ih =>
    have ih' := ih (fun a ha => valid a (.tail _ ha))
    dsimp only at ih' ⊢
    change ((_ : ℤ):ℝ)*t.2.val x v z d + Linear.evalSum _ _ _ _ _ _ = _
    unfold integerWeights at ih'
    rw [ih']
    simp only [List.map_cons,List.sum_cons,mul_add]
    congr 1
    rcases t with ⟨_ | s,e⟩
    · simp [realTerm]
    · simp [realTerm,grid_sym_eq lo hi q (exponents s) (valid _ (.head _) s rfl),mul_assoc]

theorem zero_control (r : Archive.BandRow) (hc : r.omitted.length ≤ 13) {p u : ℝ}
    (hp : (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi) (hu : 0 ≤ u ∧ u ≤ r.uHi)
    (q : DrawIndex) (ok : checkZero r q = true) :
    0 ≤ zeroPart r.omitted (p*(r.multiplier:ℝ)*(r.scale:ℝ)) p u
      (fun sh => (symControl (fun _ => r.lo) (fun _ => r.hi) q (exponents sh):ℝ)) := by
  obtain ⟨x,hx,ex⟩ := mix_interval hp
  obtain ⟨v,hv,ev⟩ := mix_interval (lo := 0) (hi := r.uHi) (by simpa using hu)
  have h := Linear.nonneg zeroBounds _ _ ok hx hv (z := 0) (by norm_num) (d := 0) (by norm_num)
  change 0 ≤ Linear.evalSum ((zeroChart r).map Prod.snd) (integerWeights (drawGrid r.lo r.hi) q (zeroChart r)) x v 0 0 at h
  rw [weighted_eval _ _ _ _ (fun t ht s hs => zeroChart_bounds r hc t ht hs)] at h
  have lower := nonneg_of_mul_nonneg_right h (unit_pos r.lo r.hi)
  dsimp only [zeroChart] at lower
  rw [zeroBasis_val] at lower
  simp only [chartAxisVal,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,ex,ev] at lower
  exact lower

end MMSFormal.MomentTwelve.Band
