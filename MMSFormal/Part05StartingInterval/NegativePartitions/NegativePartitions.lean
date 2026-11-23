import MMSFormal.Part05StartingInterval.NegativePartitions.NegativePackets

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

variable {M N B : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Fintype B]

/-- Conditional winning probability for an independently uniform j-set of marked
labels and t-set of unmarked labels. -/
noncomputable def signRate (x : M → ℝ) (y : N → ℝ) (j t : ℕ) : ℝ :=
  average univ j (fun I => average univ t (fun J =>
    if 0 ≤ (∑ i ∈ I, x i) + ∑ i ∈ J, y i then 1 else 0))

open private shuffle_average from MMSFormal.Part02MainResults.Grouping in
private theorem two_shuffles (I : Finset M) (J : Finset N) (f : Finset M → Finset N → ℝ) :
    (∑ σ : Equiv.Perm M, (∑ τ : Equiv.Perm N, f (I.map σ.toEmbedding) (J.map τ.toEmbedding)) /
        Fintype.card (Equiv.Perm N)) / Fintype.card (Equiv.Perm M) =
      average univ I.card (fun A => average univ J.card (f A)) := by
  simp_rw [shuffle_average]
  exact shuffle_average I (fun A => average univ J.card (f A))

private theorem sum_slots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : B → Finset ι) (v : ι → ℝ) :
    (∑ b, ∑ i ∈ S b, v i) = ∑ i, ((univ.filter (fun b => i ∈ S b)).card:ℝ) * v i := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←sum_filter]
  simp

/-- Each block has the uniform conditional distribution for its sign counts.
The marked labels occur at most once and have nonpositive values. Unmarked labels
occur exactly once, or are nonnegative and occur at least once. Both the
three-block deletion and the four-block covering use these hypotheses. -/
theorem sign_partition [Nonempty B] (x : M → ℝ) (y : N → ℝ)
    (I : B → Finset M) (J : B → Finset N)
    (total : 0 ≤ (∑ i, x i) + ∑ i, y i) (negative : ∀ i, x i ≤ 0)
    (single : ∀ i, (univ.filter (fun b => i ∈ I b)).card ≤ 1)
    (cover : (∀ j, (univ.filter (fun b => j ∈ J b)).card = 1) ∨
      ((∀ j, 0 ≤ y j) ∧ ∀ j, 1 ≤ (univ.filter (fun b => j ∈ J b)).card)) :
    1 ≤ ∑ b, signRate x y (I b).card (J b).card := by
  classical
  let val (σ : Equiv.Perm M) (τ : Equiv.Perm N) (b : B) : ℝ :=
    (∑ i ∈ I b, x (σ i)) + ∑ j ∈ J b, y (τ j)
  let W (σ : Equiv.Perm M) (τ : Equiv.Perm N) (b : B) : ℝ := if 0 ≤ val σ τ b then 1 else 0
  have bm (σ : Equiv.Perm M) : (∑ i, x i) ≤ ∑ b, ∑ i ∈ I b, x (σ i) := by
    rw [sum_slots, ←Equiv.sum_comp σ x]
    apply sum_le_sum
    intro i _
    apply le_trans (le_of_eq (one_mul (x (σ i))).symm)
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast single i) (negative _)
  have bn (τ : Equiv.Perm N) : (∑ i, y i) ≤ ∑ b, ∑ i ∈ J b, y (τ i) := by
    rw [sum_slots,←Equiv.sum_comp τ y]
    apply sum_le_sum
    intro i _
    rcases cover with he|⟨hn,hl⟩
    · simp [he]
    · apply le_trans (le_of_eq (one_mul (y (τ i))).symm)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl i) (hn _)
  have atLeastOne (σ : Equiv.Perm M) (τ : Equiv.Perm N) : 1 ≤ ∑ b, W σ τ b := by
    have tv : 0 ≤ ∑ b, val σ τ b := by
      simpa only [val,sum_add_distrib] using total.trans (add_le_add (bm σ) (bn τ))
    obtain ⟨b,hb⟩ : ∃ b, 0 ≤ val σ τ b := by
      by_contra! h
      exact (not_lt_of_ge tv) (sum_neg (fun i _ => h i) univ_nonempty)
    calc
      1 = W σ τ b := by simp [W,hb]
      _ ≤ ∑ b, W σ τ b := single_le_sum (fun c _ => by dsimp [W]; split_ifs <;> norm_num) (mem_univ b)
  let n : ℝ := Fintype.card (Equiv.Perm N)
  let m : ℝ := Fintype.card (Equiv.Perm M)
  have npos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have mpos : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have inner (σ : Equiv.Perm M) : 1 ≤ (∑ τ, ∑ b, W σ τ b)/n := by
    apply (le_div_iff₀ npos).mpr
    simpa [n] using sum_le_sum (s:=univ) (fun τ _ => atLeastOne σ τ)
  have outer : 1 ≤ (∑ σ, (∑ τ, ∑ b, W σ τ b)/n)/m := by
    apply (le_div_iff₀ mpos).mpr
    simpa [m] using sum_le_sum (s:=univ) (fun σ _ => inner σ)
  have exchange (σ : Equiv.Perm M) :
      (∑ τ, ∑ b, W σ τ b)/n = ∑ b, (∑ τ, W σ τ b)/n := by rw [sum_comm, sum_div]
  simp_rw [exchange] at outer
  rw [sum_comm,sum_div] at outer
  apply outer.trans_eq
  apply sum_congr rfl
  intro b _
  let f (A : Finset M) (U : Finset N) : ℝ :=
    if 0 ≤ (∑ i ∈ A, x i) + ∑ i ∈ U, y i then 1 else 0
  simpa only [n,m,W,val,signRate,f,sum_map] using two_shuffles (I b) (J b) f

end MMSFormal.Edition24
