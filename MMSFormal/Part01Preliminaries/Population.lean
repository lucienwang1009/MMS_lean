import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

/-! Winning labelled subsets and their uniform sampling probability. -/

namespace MMS
open Finset

variable {α : Type*} [DecidableEq α]

/-- Each member is a set of indices, so equal observations are counted with multiplicity. -/
noncomputable def good (s : Finset α) (k : ℕ) (x : α → ℝ) : Finset (Finset α) :=
  (s.powersetCard k).filter fun I => 0 ≤ ∑ i ∈ I, x i

/-- Uniform probability that a sample of indexed observations has nonnegative sum. -/
noncomputable def Sampling.success (s : Finset α) (k : ℕ) (x : α → ℝ) : ℝ :=
  (good s k x).card / (s.card.choose k : ℝ)

omit [DecidableEq α] in
@[simp] theorem mem_good {s I : Finset α} {k : ℕ} {x : α → ℝ} :
    I ∈ good s k x ↔ (I ⊆ s ∧ I.card = k) ∧ 0 ≤ ∑ i ∈ I, x i := by
  simp [good, mem_powersetCard]

end MMS
