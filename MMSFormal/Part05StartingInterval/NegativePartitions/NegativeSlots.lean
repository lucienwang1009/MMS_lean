import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeMixture

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

/-- Consecutive runs on a cyclic list of labels, for a fixed block profile. -/
def signSlots (n : ℕ) {q : ℕ} (w : Fin q → ℕ) (b : Fin q) : Finset (Fin n) :=
  let start := (∑ a ∈ univ.filter (fun a : Fin q => a < b), w a) % n
  univ.filter (fun i => (i.val+n-start) % n < w b)

/-- The finite incidence conditions of a run layout. A multiplicity of one on
the unmarked side works even for an unmarked negative. -/
def SlotCheck (h u k : ℕ) {q : ℕ} (w : Fin q → ℕ) (cover : Bool) : Prop :=
  (∀ b, (signSlots h w b).card = w b ∧
    (signSlots u (fun b => k-w b) b).card = k-w b) ∧
  (∀ i : Fin h, (univ.filter (fun b => i ∈ signSlots h w b)).card ≤ 1) ∧
  (∀ i : Fin u, if cover then 1 ≤ (univ.filter (fun b => i ∈ signSlots u (fun b => k-w b) b)).card
                  else (univ.filter (fun b => i ∈ signSlots u (fun b => k-w b) b)).card = 1)

instance (h u k : ℕ) {q : ℕ} (w : Fin q → ℕ) (c : Bool) : Decidable (SlotCheck h u k w c) := by
  unfold SlotCheck; infer_instance

theorem cyclic_sign_partition {h u k q : ℕ} [Nonempty (Fin q)]
    (x : Fin h → ℝ) (y : Fin u → ℝ) (w : Fin q → ℕ) (c : Bool) (check : SlotCheck h u k w c)
    (htotal : 0 ≤ (∑ i, x i) + ∑ i, y i) (hx : ∀ i, x i ≤ 0)
    (hy : c = true → ∀ i, 0 ≤ y i) :
    1 ≤ ∑ b, signRate x y (w b) (k-w b) := by
  obtain ⟨sizes,single,cover⟩ := check
  have res := sign_partition x y (signSlots h w) (signSlots u (fun b => k-w b)) htotal hx single (by
    cases c with
    | false => exact Or.inl cover
    | true => exact Or.inr ⟨hy rfl,cover⟩)
  simpa only [(fun b => (sizes b).1), (fun b => (sizes b).2)] using res

theorem signRate_nonneg {h u : ℕ} (x : Fin h → ℝ) (y : Fin u → ℝ) (j t : ℕ) :
    0 ≤ signRate x y j t := by
  apply average_nonneg
  intro I _
  apply average_nonneg
  intro J _
  split_ifs <;> norm_num

theorem signRate_zero_marks {h u : ℕ} (x : Fin h → ℝ) (y : Fin u → ℝ) (k : ℕ)
    (hk : k ≤ u) (hy : ∀ i, 0 ≤ y i) : signRate x y 0 k = 1 := by
  unfold signRate
  rw [average,powersetCard_zero]
  simp only [sum_singleton,sum_empty, zero_add, Nat.choose_zero_right,Nat.cast_one,div_one]
  have eq (J : Finset (Fin u)) : 0 ≤ ∑ i ∈ J, y i := sum_nonneg (fun i _ => hy i)
  simp only [eq,ite_true]
  exact average_const _ _ (by simpa using hk) _

end MMSFormal.Edition24
