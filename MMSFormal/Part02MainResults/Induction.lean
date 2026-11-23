import MMSFormal.Part02MainResults.Propagation

namespace MMSFormal.Edition24
open MMS

/-- All smaller admissible population sizes, with the rank allowed to change
when one or two labels are removed. The index type is kept fixed so the
hypothesis applies to the actual residual finite set. -/
def Smaller (α : Type*) [DecidableEq α] (n : ℕ) : Prop :=
  ∀ {v s : ℕ}, v < n → 0 < s → 4*s ≤ v → Star α v s

/-- Strong induction from the open starting strip used in the 24-page proof.
The first argument allows the existing small-rank proof to be used verbatim. -/
theorem star_of_inductive_strip {α : Type*} [DecidableEq α]
    (small : ∀ {n k : ℕ}, 0 < k → k ≤ 7 → 4*k < n → n < 5*k → Star α n k)
    (strip : ∀ {n k : ℕ}, 8 ≤ k → 4*k < n → n < 5*k → Smaller α n → Star α n k)
    {n k : ℕ} (hk : 0 < k) (hn : 4*k ≤ n) : Star α n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases eq_or_lt_of_le hn with he | hl
    · rw [← he]
      exact star_multiple hk 3
    by_cases hr : n < 5*k
    · by_cases low : k ≤ 7
      · exact small hk low hl hr
      · exact strip (by omega) hl hr (fun hv hs hvs => ih _ hv hs hvs)
    · have prev : 4*k ≤ n-k := by omega
      have incl := star_add_sample hk (by omega : k ≤ n-k) (ih (n-k) (by omega) hk prev)
      simpa only [Nat.sub_add_cancel (by omega : k ≤ n)] using incl

end MMSFormal.Edition24
