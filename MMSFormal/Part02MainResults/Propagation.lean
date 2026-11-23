import MMSFormal.Part03Sampling.FiniteSampling

/-! Counting and normalization for finite populations. -/

namespace MMS
open Finset

variable {α : Type*} [DecidableEq α]

/-- The paper's count formulation for populations indexed by finite subsets of `α`. -/
def Star (α : Type*) [DecidableEq α] (n k : ℕ) : Prop :=
  ∀ (s : Finset α), s.card = n → ∀ (x : α → ℝ), 0 ≤ ∑ i ∈ s, x i →
    (n - 1).choose (k - 1) ≤ (good s k x).card

theorem star_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  cases n <;> cases k <;> first | omega | exact Nat.succ_mul_choose_eq _ _

theorem star_self {k : ℕ} : Star α k k := by
  intro s hs x hx
  have h : s ∈ good s k x := mem_good.mpr ⟨⟨Subset.rfl, hs⟩, hx⟩
  simpa using Finset.card_pos.mpr ⟨s, h⟩

/-- Each negative sample has a complement of nonnegative total. Count ordered
pairs of disjoint negative and nonnegative samples from their two ends. -/
theorem star_add_sample {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : Star α n k) : Star α (n + k) k := by
  classical
  intro s hs x hx
  let allS := s.powersetCard k
  let G := good s k x
  let B := allS \ G
  let m := (n - 1).choose (k - 1)
  have hG : G ⊆ allS := filter_subset _ _
  have hB (I) (hI : I ∈ B) : (I ⊆ s ∧ I.card = k) ∧ (∑ i ∈ I, x i) < 0 := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hI
    have hi := mem_powersetCard.mp h₁
    exact ⟨hi, lt_of_not_ge fun h => h₂ (mem_good.mpr ⟨hi, h⟩)⟩
  have hinc : B.card * m ≤ G.card * n.choose k := by
    apply card_mul_le_card_mul (fun I J : Finset α => Disjoint J I)
    · intro I hi
      obtain ⟨⟨his, hic⟩, hneg⟩ := hB I hi
      have hsize : (s \ I).card = n := by rw [card_sdiff_of_subset his, hs, hic]; omega
      have hsum := sum_sdiff his (f := x)
      have htotal : 0 ≤ ∑ i ∈ s \ I, x i := by linarith
      apply (H _ hsize _ htotal).trans
      apply card_le_card
      intro J hj
      obtain ⟨⟨hsub, hcard⟩, hpos⟩ := mem_good.mp hj
      obtain ⟨hjs, hdisj⟩ := subset_sdiff.mp hsub
      exact (mem_bipartiteAbove _).mpr ⟨mem_good.mpr ⟨⟨hjs, hcard⟩, hpos⟩, hdisj⟩
    · intro J hj
      obtain ⟨⟨hjs, hjc⟩, _⟩ := mem_good.mp hj
      have hsize : (s \ J).card = n := by rw [card_sdiff_of_subset hjs, hs, hjc]; omega
      rw [← hsize, ← card_powersetCard]
      apply card_le_card
      intro I hi
      obtain ⟨hi, hd⟩ := (mem_bipartiteBelow _).mp hi
      obtain ⟨⟨his, hic⟩, _⟩ := hB I hi
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨his, hd.symm⟩, hic⟩
  have htot : B.card + G.card = (n+k).choose k := by
    change (allS \ G).card + G.card = _
    rw [card_sdiff_of_subset hG, Nat.sub_add_cancel (card_le_card hG)]
    simp [allS, hs]
  have hm : 0 < m := Nat.choose_pos (Nat.sub_le_sub_right hkn 1)
  have hid : n * m = n.choose k * k := star_identity (by omega) hk
  have hrate : B.card * k ≤ G.card * n := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hm
    calc
      B.card * k * m = B.card * m * k := by ac_rfl
      _ ≤ G.card * n.choose k * k := Nat.mul_le_mul_right _ hinc
      _ = G.card * n * m := by rw [Nat.mul_assoc, ← hid, Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left (c := n + k) _ (by omega)
  rw [star_identity (by omega) hk, ← htot, Nat.add_mul, Nat.add_mul]
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_right hrate (G.card*k)

/-- The divisible case, including the left endpoint of the manuscript's interval. -/
theorem star_multiple {k : ℕ} (hk : 0 < k) (a : ℕ) :
    Star α ((a+1)*k) k := by
  induction a with
  | zero => simpa using (star_self (α := α) (k := k))
  | succ a ih =>
    rw [Nat.succ_mul]
    exact star_add_sample hk (by rw [Nat.succ_mul]; omega) ih

/-- Strong induction converts the open starting interval into the full half-line. -/
theorem star_of_initial_interval {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (base : ∀ s, a*k < s → s < (a+1)*k → Star α s k)
    (n : ℕ) (hn : a*k ≤ n) : Star α n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    rcases eq_or_lt_of_le hn with he | hlt
    · rw [← he]
      exact star_multiple hk b
    by_cases htop : n < (b+1+1)*k
    · exact base n hlt htop
    rw [Nat.succ_mul] at htop
    have hprev : (b+1)*k ≤ n-k := by omega
    have hkn : k ≤ n-k := by rw [Nat.succ_mul] at hprev; omega
    have H := star_add_sample hk hkn (ih (n-k) (by omega) hprev)
    simpa [Nat.sub_add_cancel (by omega : k ≤ n)] using H

end MMS

namespace MMS
open Finset Sampling

theorem star_iff_probability {α : Type*} (s : Finset α) {k : ℕ} (x : α → ℝ)
    (hk : 0 < k) (hks : k ≤ s.card) :
    (s.card-1).choose (k-1) ≤ (good s k x).card ↔ (k : ℝ)/s.card ≤ success s k x := by
  have hn := lt_of_lt_of_le hk hks
  have hnr : 0 < (s.card : ℝ) := by exact_mod_cast hn
  have hc : 0 < (s.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hks
  rw [success, div_le_div_iff₀ hnr hc]
  have h := star_identity hn hk
  rw [mul_comm, ← Nat.cast_mul, ← h, Nat.cast_mul, mul_comm (s.card : ℝ), mul_le_mul_iff_left₀ hnr]
  exact_mod_cast Iff.rfl

/-- Centering and positive rescaling transfer any probability bound at most one
from unit variance to nonnegative-total populations, including constant inputs. -/
theorem success_of_normalized {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    {k : ℕ} {T : ℝ} (hk : 0 < k) (hkn : k < s.card) (hT : T ≤ 1)
    (htotal : 0 ≤ ∑ i ∈ s, x i)
    (H : ∀ y : α → ℝ, (∑ i ∈ s, y i) = 0 →
      varianceCoeff s.card k * (∑ i ∈ s, y i^2) = 1 → T ≤ success s k y) :
    T ≤ success s k x := by
  classical
  have hns : 0 < (s.card : ℝ) := by exact_mod_cast (by omega : 0 < s.card)
  let μ : ℝ := (∑ i ∈ s, x i)/s.card
  have hμ : 0 ≤ μ := div_nonneg htotal hns.le
  let t := fun i => x i - μ
  have ht : (∑ i ∈ s, t i) = 0 := by
    simp [t, μ, sum_sub_distrib]
    field_simp
    ring
  let V := ∑ i ∈ s, (t i)^2
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hsub {I : Finset α} : (∑ i ∈ I, t i) ≤ ∑ i ∈ I, x i :=
    sum_le_sum fun _ _ => sub_le_self _ hμ
  rcases eq_or_lt_of_le hV with he | hv
  · have hzero (i) (hi : i ∈ s) : t i = 0 := by
      have hle : (t i)^2 ≤ V := single_le_sum (fun j _ => sq_nonneg (t j)) hi
      nlinarith [sq_nonneg (t i)]
    have heq : good s k x = s.powersetCard k := by
      apply filter_eq_self.mpr
      intro I hI
      have hzi : (∑ i ∈ I, t i) = 0 := sum_eq_zero fun i hi => hzero i ((mem_powersetCard.mp hI).1 hi)
      linarith [hsub (I := I)]
    rw [success,heq,card_powersetCard,div_self (by exact_mod_cast (Nat.choose_pos hkn.le).ne')]
    exact hT
  · have hc : 0 < varianceCoeff s.card k := by
      have h₁ : (k : ℝ) < s.card := by exact_mod_cast hkn
      have h₂ : (1 : ℝ) < s.card := by exact_mod_cast (by omega : 1 < s.card)
      unfold varianceCoeff
      exact div_pos (mul_pos (by exact_mod_cast hk) (sub_pos.mpr h₁)) (mul_pos hns (sub_pos.mpr h₂))
    let σ := Real.sqrt (varianceCoeff s.card k * V)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hc hv)
    have hσsq : σ^2 = varianceCoeff s.card k * V := Real.sq_sqrt (mul_nonneg hc.le hv.le)
    let y := fun i => t i / σ
    have hy : (∑ i ∈ s, y i) = 0 := by simp [y, ← sum_div, ht]
    have hyn : varianceCoeff s.card k * (∑ i ∈ s, y i ^ 2) = 1 := by
      simp only [y, div_pow, ← sum_div]
      change varianceCoeff s.card k * (V / σ^2) = 1
      rw [← mul_div_assoc, ← hσsq, div_self (pow_ne_zero _ hσ.ne')]
    have hgood : good s k y ⊆ good s k x := by
      intro I hi
      obtain ⟨hI, hpos⟩ := mem_good.mp hi
      simp only [y, ← sum_div] at hpos
      exact mem_good.mpr ⟨hI, (by simpa [div_mul_cancel₀ _ hσ.ne'] using mul_nonneg hpos hσ.le : 0 ≤ ∑ i ∈ I, t i).trans hsub⟩
    exact (H y hy hyn).trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hgood) (by positivity))

theorem star_of_normalized {α : Type*} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hkn : k < n)
    (H : ∀ (s : Finset α), s.card = n → ∀ y : α → ℝ,
      (∑ i ∈ s, y i) = 0 →
      varianceCoeff s.card k * (∑ i ∈ s, y i^2) = 1 →
      (k : ℝ)/s.card ≤ success s k y) : Star α n k := by
  intro s hs x hx
  have hj : k < s.card := hs ▸ hkn
  rw [← hs]
  apply (star_iff_probability s x hk hj.le).mpr
  exact success_of_normalized s x hk hj (by
    apply (div_le_one (by exact_mod_cast (show 0 < s.card by omega))).mpr
    exact_mod_cast hj.le) hx (H s hs)

end MMS
