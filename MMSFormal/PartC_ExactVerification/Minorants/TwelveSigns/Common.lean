import MMSFormal.PartC_ExactVerification.Minorants.PolynomialMinorant
import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive

namespace MMSFormal.MomentTwelve.Archive

def FixedRow.passes (r : FixedRow) : Bool :=
  PolynomialMinorant.check r.omitted r.scale &&
    (r.selected == r.omitted || PolynomialMinorant.check r.selected r.scale)

theorem FixedRow.minorizes (r : FixedRow) (h : r.passes = true) (b : Bool) (x : ℝ) :
    TwoMark.Archive.value (if b then r.selected else r.omitted) x ≤
      r.scale*(if 0 ≤ x then 1 else 0) := by
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  cases b with
  | false => exact PolynomialMinorant.sound h.1 x
  | true =>
    rcases h.2 with eq | pass
    · simpa only [eq] using PolynomialMinorant.sound h.1 x
    · exact PolynomialMinorant.sound pass x

def BandRow.passes (r : BandRow) : Bool :=
  PolynomialMinorant.check r.omitted r.scale &&
    (r.selected == r.omitted || PolynomialMinorant.check r.selected r.scale)

theorem BandRow.minorizes (r : BandRow) (h : r.passes = true) (b : Bool) (x : ℝ) :
    TwoMark.Archive.value (if b then r.selected else r.omitted) x ≤
      r.scale*(if 0 ≤ x then 1 else 0) := by
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  cases b with
  | false => exact PolynomialMinorant.sound h.1 x
  | true =>
    rcases h.2 with eq | pass
    · simpa only [eq] using PolynomialMinorant.sound h.1 x
    · exact PolynomialMinorant.sound pass x


end MMSFormal.MomentTwelve.Archive
