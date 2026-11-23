import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeRows

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

theorem boundary_8_4 (R : SignRow 4 21 true) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem boundary_8_5 (R : SignRow 5 20 true) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem boundary_8_6 (R : SignRow 6 19 true) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 8 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem boundary_8_7 (R : SignRow 7 18 true) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 8 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem boundary_8_8 (R : SignRow 8 17 true) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 8 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 8 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 8 (by decide) rfl
  sign_close R 8

theorem boundary_8_9 (R : SignRow 9 16 false) :
    boundaryRate 8 ≤ success univ 8 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 8 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 8 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 8 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 8 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 8

theorem boundary_9_4 (R : SignRow 4 24 true) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem boundary_9_5 (R : SignRow 5 23 true) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem boundary_9_6 (R : SignRow 6 22 true) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 9 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem boundary_9_7 (R : SignRow 7 21 true) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 9 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem boundary_9_8 (R : SignRow 8 20 true) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 9 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 9 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 9 (by decide) rfl
  sign_close R 9

theorem boundary_9_9 (R : SignRow 9 19 false) :
    boundaryRate 9 ≤ success univ 9 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 9 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 9 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 9 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 9 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 9

theorem boundary_10_4 (R : SignRow 4 27 true) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem boundary_10_5 (R : SignRow 5 26 true) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem boundary_10_6 (R : SignRow 6 25 true) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 10 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem boundary_10_7 (R : SignRow 7 24 true) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 10 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem boundary_10_8 (R : SignRow 8 23 true) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 10 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 10 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 10 (by decide) rfl
  sign_close R 10

theorem boundary_10_9 (R : SignRow 9 22 false) :
    boundaryRate 10 ≤ success univ 10 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 10 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 10 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 10 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 10 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 10

end MMSFormal.Edition24
