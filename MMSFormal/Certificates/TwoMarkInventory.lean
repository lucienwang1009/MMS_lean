import Mathlib.Data.Real.Basic

/-! The 55 two-mark rectangles used at ranks at most seven. Endpoints are in thousandths. -/

namespace MMSFormal.TwoMark.Inventory

inductive Scope
  | fixed (n k : ℕ)
  deriving DecidableEq, Repr

def Scope.applies : Scope → ℕ → ℕ → Prop
  | .fixed a b, n, k => n = a ∧ k = b

/-- Coordinate bounds are the integers printed in the archive, in units of 1/1000. -/
structure Row where
  scope : Scope
  mLo : ℕ
  mHi : ℕ
  dLo : ℕ
  dHi : ℕ
  deriving DecidableEq, Repr

def Row.contains (r : Row) (M D : ℝ) : Prop :=
  (r.mLo:ℝ)/1000 ≤ M ∧ M ≤ (r.mHi:ℝ)/1000 ∧ (r.dLo:ℝ)/1000 ≤ D ∧ D ≤ (r.dHi:ℝ)/1000

def staircase (b : Scope) (top : ℕ) : List Row :=
  [⟨b, 0, 750, 1700, top⟩, ⟨b, 750, 1000, 1625, top⟩,
   ⟨b, 1000, 1250, 1475, top⟩, ⟨b, 1250, 1500, 1300, top⟩,
   ⟨b, 1500, 1600, 1200, top⟩]

def fixedStairs : List Row :=
  staircase (.fixed 25 6) 1840 ++ staircase (.fixed 29 6) 1890 ++
  staircase (.fixed 29 7) 1840 ++ staircase (.fixed 30 7) 1840 ++
  staircase (.fixed 31 7) 1840 ++ staircase (.fixed 32 7) 1890 ++
  staircase (.fixed 33 7) 1890 ++ staircase (.fixed 34 7) 1890 ++
  staircase (.fixed 21 5) 1840 ++ staircase (.fixed 22 5) 1840 ++
  staircase (.fixed 23 5) 1890

end MMSFormal.TwoMark.Inventory
