import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeRows

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

theorem boundary_5_4 (R : SignRow 4 12 true) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 5 (by decide) rfl
  sign_close R 5

theorem boundary_5_5 (R : SignRow 5 11 true) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 5 (by decide) rfl
  sign_close R 5

theorem boundary_5_6 (R : SignRow 6 10 true) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 5 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 5 (by decide) rfl
  sign_close R 5

theorem boundary_5_7 (R : SignRow 7 9 true) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 5 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 5 (by decide) rfl
  sign_close R 5

theorem boundary_5_8 (R : SignRow 8 8 true) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 5 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 5 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 5 (by decide) rfl
  sign_close R 5

theorem boundary_5_9 (R : SignRow 9 7 false) :
    boundaryRate 5 ≤ success univ 5 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 5 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 5 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 5 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 5 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 5

theorem boundary_6_4 (R : SignRow 4 15 true) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 6 (by decide) rfl
  sign_close R 6

theorem boundary_6_5 (R : SignRow 5 14 true) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 6 (by decide) rfl
  sign_close R 6

theorem boundary_6_6 (R : SignRow 6 13 true) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 6 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 6 (by decide) rfl
  sign_close R 6

theorem boundary_6_7 (R : SignRow 7 12 true) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 6 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 6 (by decide) rfl
  sign_close R 6

theorem boundary_6_8 (R : SignRow 8 11 true) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 6 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 6 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 6 (by decide) rfl
  sign_close R 6

theorem boundary_6_9 (R : SignRow 9 10 false) :
    boundaryRate 6 ≤ success univ 6 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 6 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 6 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 6 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 6 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 6

theorem boundary_7_4 (R : SignRow 4 18 true) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![1,1,1] : Fin 3 → ℕ) false
  have := R.zero 7 (by decide) rfl
  sign_close R 7

theorem boundary_7_5 (R : SignRow 5 17 true) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![1,1,2] : Fin 3 → ℕ) false
  have := R.zero 7 (by decide) rfl
  sign_close R 7

theorem boundary_7_6 (R : SignRow 6 16 true) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![1,2,2] : Fin 3 → ℕ) false
  sign_layout R 7 (![1,1,3] : Fin 3 → ℕ) false
  have := R.zero 7 (by decide) rfl
  sign_close R 7

theorem boundary_7_7 (R : SignRow 7 15 true) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![1,2,3] : Fin 3 → ℕ) false
  sign_layout R 7 (![2,2,2] : Fin 3 → ℕ) false
  have := R.zero 7 (by decide) rfl
  sign_close R 7

theorem boundary_7_8 (R : SignRow 8 14 true) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![1,2,4] : Fin 3 → ℕ) false
  sign_layout R 7 (![2,2,3] : Fin 3 → ℕ) false
  sign_layout R 7 (![1,3,3] : Fin 3 → ℕ) false
  have := R.zero 7 (by decide) rfl
  sign_close R 7

theorem boundary_7_9 (R : SignRow 9 13 false) :
    boundaryRate 7 ≤ success univ 7 (Sum.elim R.x R.y) := by
  sign_coeffs R
  sign_layout R 7 (![0,4,4] : Fin 3 → ℕ) false
  sign_layout R 7 (![1,3,4] : Fin 3 → ℕ) false
  sign_layout R 7 (![2,3,3] : Fin 3 → ℕ) false
  sign_layout R 7 (![2,2,4] : Fin 3 → ℕ) false
  sign_close R 7

end MMSFormal.Edition24
