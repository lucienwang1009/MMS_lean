import MMSFormal.PartC_ExactVerification.Covers.CoordinateCover
import MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkDomain
import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveZero
import MMSFormal.Part05StartingInterval.PolynomialBounds.BandTwelveMarked
import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.BandBlock0

namespace MMSFormal.MomentTwelve.Band
open Finset MMS.Sampling Archive
open MMSFormal.OneMark.Continuous (Row supportOK physicalFrame_of_support)
open CoordinateCover (oneBox)

def DensityBox (r : BandRow) (p u : ℝ) :=
  (r.pLo:ℝ) ≤ p ∧ p ≤ r.pHi ∧ 0 ≤ u ∧ u ≤ r.uHi

/-- The arithmetic obligations use only the two sampling parameters, a signed
mark when present, and four coordinates from the residual support. -/
structure ZeroScores : Prop where
  zero : ∀ r ∈ bandRows, r.mark = none → ∀ {p u : ℝ}, DensityBox r p u →
    ∀ z : Fin 4 → ℝ, (∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi) →
    0 ≤ zeroPart r.omitted (p*r.multiplier*r.scale) p u (fun s => sym s z)

def physicalRow (r : BandRow) (a b : ℚ) : Row :=
  ⟨r.pLo,r.pHi,r.uHi,a,b,(if 0 ≤ a then -r.lo else r.hi),r.lo,r.hi,decide (0 ≤ a),
    fun v => if v then r.selected else r.omitted⟩

private def check (r : BandRow) : Bool :=
  decide (0 < r.scale ∧ r.omitted.length ≤ 13 ∧ r.selected.length ≤ 13) &&
  match r.mark with
  | none => true
  | some (a,b) => supportOK (physicalRow r a b)

private theorem checked : bandRows.all check = true := by decide +kernel

/-- Every polynomial in the 21 band records minorizes the event indicator. -/
private theorem minorant (r : BandRow) (hr : r ∈ bandRows) (b : Bool) (x : ℝ) :
    TwoMark.Archive.value (if b then r.selected else r.omitted) x ≤
      r.scale*(if 0 ≤ x then 1 else 0) :=
  r.minorizes (List.all_eq_true.mp bandBlock0_pass r (show r ∈ bandBlock0 from hr)) b x

variable {α : Type*} [DecidableEq α]

theorem zero_probability (h : ZeroScores) (r : BandRow) (hr : r ∈ bandRows) (zero : r.mark = none)
    (S : Finset α) (x : α → ℝ) {k : ℕ} (hn : 12 ≤ S.card) (hk : 0 < k) (hkn : k < S.card)
    (dom : DensityBox r ((k:ℝ)/S.card) (1/(k:ℝ))) (hz : ∑ i ∈ S, x i = 0)
    (hv : varianceCoeff S.card k * (∑ i ∈ S, x i^2) = 1)
    (support : ∀ i ∈ S, (r.lo:ℝ) ≤ x i ∧ x i ≤ r.hi) :
    ((k:ℝ)/S.card)*(r.multiplier:ℝ) ≤ success S k x := by
  have data := List.all_eq_true.mp checked r hr
  simp only [check,zero,Bool.and_true,decide_eq_true_eq] at data
  apply zero_bound S x r.omitted (by exact_mod_cast data.1) hn hkn.le hz rfl data.2.1
    (minorant r hr false) support
  intro z hs
  exact zero_score _ _ hn hk hkn _ hv _ data.2.1 _ z (h.zero r hr zero dom z hs)

theorem zero_population {n k : ℕ} (h : ZeroScores) (r : BandRow) (hr : r ∈ bandRows)
    (which : r.mark = none) (P : TwoMark.Population α n k) (hk : 8 ≤ k)
    (dom : DensityBox r ((k:ℝ)/n) (1/(k:ℝ)))
    (box : (oneBox r.mark r.lo r.hi).contains P.M P.D) : ((k:ℝ)/n)*(r.multiplier:ℝ) ≤ P.F := by
  have n₄ := P.four
  have size := P.size
  rw [which] at box
  have hd : DensityBox r ((k:ℝ)/P.s.card) (1/(k:ℝ)) := size.symm ▸ dom
  simpa only [size] using zero_probability h r hr which P.s P.x (by omega) (by omega) (by omega)
    hd P.centered P.unitVariance (CoordinateCover.unmarked_support P box)

theorem population_at {n k : ℕ} (h : ZeroScores) (r : BandRow) (hr : r ∈ bandRows)
    (score : ∀ {a b : ℚ}, r.mark = some (a,b) →
      ∀ {p u y : ℝ}, DensityBox r p u → (a:ℝ) ≤ y ∧ y ≤ b →
      ∀ z : Fin 4 → ℝ, (∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ r.hi) →
      0 ≤ markPart (fun v => if v then r.selected else r.omitted) (p*r.multiplier*r.scale)
        p u y (fun s => sym s z))
    (P : TwoMark.Population α n k) (hk : 8 ≤ k)
    (dom : DensityBox r ((k:ℝ)/n) (1/(k:ℝ)))
    (box : (oneBox r.mark r.lo r.hi).contains P.M P.D) : ((k:ℝ)/n)*(r.multiplier:ℝ) ≤ P.F := by
  have n₄ := P.four
  have data := List.all_eq_true.mp checked r hr
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨⟨scale,d₀,d₁⟩,frame⟩ := data
  cases which : r.mark with
  | none => exact zero_population h r hr which P hk dom box
  | some ab =>
    obtain ⟨a,b⟩ := ab
    rw [which] at frame box
    let t := physicalRow r a b
    have bounds := CoordinateCover.marked_bounds box
    have region : t.contains P.M P.D := by
      by_cases sign : 0 ≤ a <;> simpa [t,physicalRow,Row.contains,Row.mark,sign] using bounds
    have app : t.applies n k := ⟨dom.1,dom.2.1,dom.2.2.2⟩
    obtain ⟨f,support⟩ := physicalFrame_of_support t frame P app region
    let cs := fun v : Bool => if v then r.selected else r.omitted
    have deg (v : Bool) : (cs v).length ≤ 13 := by cases v <;> assumption
    apply frame_bound f cs (by exact_mod_cast scale) (by omega) (by omega) deg
      (minorant r hr) support
    intro z hz
    exact mark_score n k (by omega) hk (by omega) cs deg _ _ z
      (score which dom ⟨region.1,region.2.1⟩ z hz)

end MMSFormal.MomentTwelve.Band
