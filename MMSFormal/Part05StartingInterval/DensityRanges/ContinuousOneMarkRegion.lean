import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MMSFormal.OneMark.Continuous

/-- The union of certified boxes in the original density and extremal coordinates. -/
def CoveredAt (n k : ℕ) (M D : ℝ) : Prop :=
  ∃ r ∈ rows, r.applies n k ∧ r.contains M D

private theorem range_apply {k : ℕ} (hk : 8 ≤ k) : 1/(k:ℝ) ≤ 1/8 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

private theorem range_apply_mid {k : ℕ} (hk : 9 ≤ k) : 1/(k:ℝ) ≤ 1/9 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

theorem middle_cover {n k : ℕ} {M D : ℝ} (hk : 9 ≤ k)
    (hp : 4/19 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 2/9)
    (coords : (19/20 ≤ M ∧ M ≤ 5/4 ∧ D ≤ 11/10) ∨
      (5/4 ≤ M ∧ M ≤ 3/2 ∧ D ≤ 31/20) ∨ (3/2 ≤ M ∧ M ≤ 17/10 ∧ D ≤ 11/10) ∨
      (M ≤ 5/4 ∧ 11/10 ≤ D ∧ D ≤ 3/2)) : CoveredAt n k M D := by
  have hu := range_apply_mid hk
  norm_num at hu
  obtain ⟨hp₁,hp₂⟩ := hp
  rcases coords with h | h | h | ⟨hm,hd₁,hd₂⟩
  · exact ⟨mid1,by simp [rows,middleRows],by norm_num [mid1,Row.applies]; tauto,
      by norm_num [Row.contains,Row.mark,mid1] at *; exact h⟩
  · exact ⟨mid2,by simp [rows,middleRows],by norm_num [mid2,Row.applies]; tauto,
      by norm_num [Row.contains,Row.mark,mid2] at *; exact h⟩
  · exact ⟨mid3,by simp [rows,middleRows],by norm_num [mid3,Row.applies]; tauto,
      by norm_num [Row.contains,Row.mark,mid3] at *; exact h⟩
  · rcases le_total D (13/10) with h | h
    · refine ⟨mid4,by simp [rows,middleRows],by norm_num [mid4,Row.applies]; tauto,?_⟩
      norm_num [mid4,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hm⟩
    refine ⟨mid5,by simp [rows,middleRows],by norm_num [mid5,Row.applies]; tauto,?_⟩
    norm_num [mid5,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hm⟩

theorem upperA_cover {n k : ℕ} {M D : ℝ} (hk : 8 ≤ k)
    (hp : 1/5 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 5/24)
    (coords : (0 ≤ M ∧ M ≤ 3/2 ∧ D ≤ 31/20) ∨
      (3/2 ≤ M ∧ M ≤ 17/10 ∧ D ≤ 11/10)) : CoveredAt n k M D := by
  have hu := range_apply hk
  norm_num at hu
  obtain ⟨hp₁,hp₂⟩ := hp
  rcases coords with ⟨h0,hm,hd⟩ | h
  · rcases le_total M (13/20) with m1 | m1
    · refine ⟨upperA1,by simp [rows,upperRows],by norm_num [upperA1,Row.applies]; tauto,?_⟩
      norm_num [upperA1,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    rcases le_total M (19/20) with m2 | m2
    · refine ⟨upperA2,by simp [rows,upperRows],by norm_num [upperA2,Row.applies]; tauto,?_⟩
      norm_num [upperA2,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    rcases le_total M (5/4) with m3 | m3
    · refine ⟨upperA3,by simp [rows,upperRows],by norm_num [upperA3,Row.applies]; tauto,?_⟩
      norm_num [upperA3,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    refine ⟨upperA4,by simp [rows,upperRows],by norm_num [upperA4,Row.applies]; tauto,?_⟩
    norm_num [upperA4,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
  · refine ⟨upperA5,by simp [rows,upperRows],by norm_num [upperA5,Row.applies]; tauto,?_⟩
    norm_num [upperA5,Row.contains,Row.mark]; assumption

theorem upperB_cover {n k : ℕ} {M D : ℝ} (hk : 8 ≤ k)
    (hp : 5/24 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 4/19)
    (coords : (0 ≤ M ∧ M ≤ 3/2 ∧ D ≤ 31/20) ∨
      (3/2 ≤ M ∧ M ≤ 171/100 ∧ D ≤ 11/10)) : CoveredAt n k M D := by
  have hu := range_apply hk
  norm_num at hu
  obtain ⟨hp₁,hp₂⟩ := hp
  rcases coords with ⟨h0,hm,hd⟩ | h
  · rcases le_total M (13/20) with m1 | m1
    · refine ⟨upperB1,by simp [rows,upperRows],by norm_num [upperB1,Row.applies]; tauto,?_⟩
      norm_num [upperB1,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    rcases le_total M (19/20) with m2 | m2
    · refine ⟨upperB2,by simp [rows,upperRows],by norm_num [upperB2,Row.applies]; tauto,?_⟩
      norm_num [upperB2,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    rcases le_total M (5/4) with m3 | m3
    · refine ⟨upperB3,by simp [rows,upperRows],by norm_num [upperB3,Row.applies]; tauto,?_⟩
      norm_num [upperB3,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
    refine ⟨upperB4,by simp [rows,upperRows],by norm_num [upperB4,Row.applies]; tauto,?_⟩
    norm_num [upperB4,Row.contains,Row.mark]; exact ⟨by linarith,by linarith,hd⟩
  · refine ⟨upperB5,by simp [rows,upperRows],by norm_num [upperB5,Row.applies]; tauto,?_⟩
    norm_num [upperB5,Row.contains,Row.mark]; assumption

end MMSFormal.OneMark.Continuous
