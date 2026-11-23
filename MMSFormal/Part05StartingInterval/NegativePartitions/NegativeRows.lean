import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeSlots
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeFixed
import Mathlib.Tactic.NormNum

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

/-- Data used by a concrete row of the sign-partition argument. -/
structure SignRow (h u : ℕ) (allNegMarked : Bool) where
  x : Fin h → ℝ
  y : Fin u → ℝ
  total : 0 ≤ (∑ i, x i) + ∑ i, y i
  negative : ∀ i, x i ≤ 0
  outside : allNegMarked = true → ∀ i, 0 ≤ y i

namespace SignRow
variable {h u : ℕ} {allMarked : Bool} (R : SignRow h u allMarked)

noncomputable def rate (k j : ℕ) : ℝ := signRate R.x R.y j (k-j)
theorem nonneg (k j : ℕ) : 0 ≤ R.rate k j := signRate_nonneg _ _ _ _
theorem zero (k : ℕ) (hk : k ≤ u) (ha : allMarked = true) : R.rate k 0 = 1 := by
  simpa [rate] using signRate_zero_marks R.x R.y k hk (R.outside ha)
theorem mix (k : ℕ) :
    success univ k (Sum.elim R.x R.y) =
      ∑ j ∈ range (k+1), layerMass (h+u) h k j * R.rate k j := by
  simpa only [Fintype.card_fin,rate] using sign_mixture R.x R.y k
theorem layout (k : ℕ) {q : ℕ} [Nonempty (Fin q)] (w : Fin q → ℕ) (cyclic : Bool)
    (c : SlotCheck h u k w cyclic) (hc : cyclic = true → allMarked = true) :
    1 ≤ ∑ b, R.rate k (w b) :=
  cyclic_sign_partition R.x R.y w cyclic c R.total R.negative (fun a => R.outside (hc a))
end SignRow

macro "sign_layout" R:ident k:num w:term:max c:term:max : tactic =>
  `(tactic| (
    have layoutBound := SignRow.layout $R $k $w $c (by decide +kernel) (by decide)
    norm_num [Fin.sum_univ_succ] at layoutBound))

macro "sign_coeffs" R:term : tactic =>
  `(tactic| (rw [SignRow.mix $R]; norm_num [boundaryRate,layerMass,layerWays,Finset.sum_range_succ,
        Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]))

macro "sign_close" R:ident k:num : tactic =>
  `(tactic| linarith [SignRow.nonneg $R $k 0, SignRow.nonneg $R $k 1, SignRow.nonneg $R $k 2, SignRow.nonneg $R $k 3, SignRow.nonneg $R $k 4, SignRow.nonneg $R $k 5, SignRow.nonneg $R $k 6, SignRow.nonneg $R $k 7, SignRow.nonneg $R $k 8, SignRow.nonneg $R $k 9, SignRow.nonneg $R $k 10])

theorem boundary_2_4 (R : SignRow 4 3 true) : boundaryRate 2 ≤ success univ 2 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 2 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 2 (by decide) rfl
  have := R.nonneg 2 2
  linarith

end MMSFormal.Edition24
