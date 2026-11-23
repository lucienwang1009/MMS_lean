import MMSFormal.Part03Sampling.FiniteSampling

namespace MMSFormal.TwoMark
open Finset MMS.Sampling

/-- A centered, normalized population in the starting strip with two marked labels. -/
structure Population (α : Type*) [DecidableEq α] (n k : ℕ) where
  s : Finset α
  x : α → ℝ
  size : s.card = n
  nonempty : s.Nonempty
  centered : ∑ i ∈ s, x i = 0
  unitVariance : varianceCoeff s.card k * (∑ i ∈ s, x i ^ 2) = 1
  rank : 2 ≤ k
  four : 4*k < n

variable {α : Type*} [DecidableEq α] {n k : ℕ}

noncomputable def Population.M (P : Population α n k) : ℝ := P.s.sup' P.nonempty P.x
noncomputable def Population.D (P : Population α n k) : ℝ := -(P.s.inf' P.nonempty P.x)
noncomputable def Population.F (P : Population α n k) : ℝ := success P.s k P.x


theorem Population.count_of_probability (P : Population α n k) (h : (k:ℝ)/n ≤ P.F) :
    (n-1).choose (k-1) ≤ (MMS.good P.s k P.x).card := by
  have hk := P.rank
  have hn := P.four
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  change (k:ℝ)/n ≤ ((MMS.good P.s k P.x).card:ℝ)/P.s.card.choose k at h
  rw [P.size] at h
  have bound := (div_le_div_iff₀ hn₀ hc).mp h
  have id : n*(n-1).choose (k-1) = n.choose k*k := by
    cases n <;> cases k <;> first | omega | exact Nat.succ_mul_choose_eq _ _
  have natural : n.choose k*k ≤ n*(MMS.good P.s k P.x).card := by
    exact_mod_cast (show (n.choose k:ℝ)*k ≤ n*(MMS.good P.s k P.x).card by linarith only [bound])
  rw [← id] at natural
  exact Nat.le_of_mul_le_mul_left natural (by omega)

end MMSFormal.TwoMark
