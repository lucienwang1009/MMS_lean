import MMSFormal.Part03Sampling.LowerBoundAtMean
import MMSFormal.Part04LargeEntries.PositiveEntry.ContinuousBound

namespace MMSFormal.Regional
open Finset MMS.Sampling
variable {α : Type*} [DecidableEq α] {n k : ℕ}

theorem extrema (P : TwoMark.Population α n k) : 0 ≤ P.M ∧ 0 ≤ P.D := by
  constructor
  · by_contra! h
    have s := sum_neg (fun i hi => (le_sup' P.x hi).trans_lt h) P.nonempty
    linarith [P.centered]
  · by_contra! h
    change -(P.s.inf' P.nonempty P.x) < 0 at h
    have h' : 0 < P.s.inf' P.nonempty P.x := by linarith
    have s := sum_pos (fun i hi => h'.trans_le (inf'_le P.x hi)) P.nonempty
    linarith [P.centered]

theorem basic_complement (P : TwoMark.Population α n k) (hn : n ≤ 5*k) :
    Spectral.ComplementBound P (1547/10000) := by
  intro C _ hc hpos
  have h₄ := P.four
  exact Complement.universal C P.x P.rank (by omega) (by omega) hpos.le

end MMSFormal.Regional
