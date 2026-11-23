import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeRows

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

theorem boundary_2_5 (R : SignRow 5 2 true) :
    boundaryRate 2 ≤ success univ 2 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 2 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 2 (by decide) rfl
  sign_close R 2

theorem boundary_2_6 (R : SignRow 6 1 true) :
    boundaryRate 2 ≤ success univ 2 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 2 (![1,2,2] : Fin 3 → ℕ) false
  sign_close R 2

theorem boundary_3_4 (R : SignRow 4 6 true) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 3 (by decide) rfl
  sign_close R 3

theorem boundary_3_5 (R : SignRow 5 5 true) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 3 (by decide) rfl
  sign_close R 3

theorem boundary_3_6 (R : SignRow 6 4 true) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 3 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 3 (by decide) rfl
  sign_close R 3

theorem boundary_3_7 (R : SignRow 7 3 true) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 3 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 3 (by decide) rfl
  sign_close R 3

theorem boundary_3_8 (R : SignRow 8 2 true) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 3 (![1,3,3] : Fin 3 → ℕ) false
  sign_close R 3

theorem boundary_3_9 (R : SignRow 9 1 false) :
    boundaryRate 3 ≤ success univ 3 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 3 (![2,3,3] : Fin 3 → ℕ) false
  sign_close R 3

theorem boundary_4_4 (R : SignRow 4 9 true) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 4 (by decide) rfl
  sign_close R 4

theorem boundary_4_5 (R : SignRow 5 8 true) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 4 (by decide) rfl
  sign_close R 4

theorem boundary_4_6 (R : SignRow 6 7 true) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 4 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 4 (by decide) rfl
  sign_close R 4

theorem boundary_4_7 (R : SignRow 7 6 true) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 4 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 4 (by decide) rfl
  sign_close R 4

theorem boundary_4_8 (R : SignRow 8 5 true) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 4 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 4 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 4 (by decide) rfl
  sign_close R 4

theorem boundary_4_9 (R : SignRow 9 4 false) :
    boundaryRate 4 ≤ success univ 4 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 4 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 4 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 4 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 4 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 4

end MMSFormal.Edition24
