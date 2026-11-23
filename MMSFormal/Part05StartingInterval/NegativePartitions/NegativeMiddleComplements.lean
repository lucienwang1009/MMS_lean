import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeRows

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

theorem complement_0_4 (R : SignRow 4 23 true) :
    (18886:ℝ)/82225 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,1,1] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_0_5 (R : SignRow 5 22 true) :
    (18886:ℝ)/82225 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,1,2] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_1_4 (R : SignRow 4 25 true) :
    (16190:ℝ)/69069 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,1,1] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_1_5 (R : SignRow 5 24 true) :
    (16190:ℝ)/69069 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,1,2] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_1_6 (R : SignRow 6 23 true) :
    (16190:ℝ)/69069 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,2,2] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_1_7 (R : SignRow 7 22 true) :
    (16190:ℝ)/69069 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,2,3] : Fin 4 → ℕ) true
  sign_layout R 8 (![1,2,2,2] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_1_8 (R : SignRow 8 21 true) :
    (16190:ℝ)/69069 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,3,3] : Fin 4 → ℕ) true
  sign_layout R 8 (![2,2,2,2] : Fin 4 → ℕ) true
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem complement_2_4 (R : SignRow 4 25 true) :
    (1292:ℝ)/5655 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,1,1] : Fin 4 → ℕ) true
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem complement_2_5 (R : SignRow 5 24 true) :
    (1292:ℝ)/5655 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,1,2] : Fin 4 → ℕ) true
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem complement_3_4 (R : SignRow 4 27 true) :
    (79981:ℝ)/350610 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,1,1] : Fin 4 → ℕ) true
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem complement_3_5 (R : SignRow 5 26 true) :
    (79981:ℝ)/350610 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,1,2] : Fin 4 → ℕ) true
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem complement_4_4 (R : SignRow 4 29 true) :
    (22977:ℝ)/100688 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,1,1,1] : Fin 4 → ℕ) true
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem complement_4_5 (R : SignRow 5 28 true) :
    (22977:ℝ)/100688 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,1,1,2] : Fin 4 → ℕ) true
  have := R.zero 10 (by decide) rfl
  sign_close R 10

end MMSFormal.Edition24
