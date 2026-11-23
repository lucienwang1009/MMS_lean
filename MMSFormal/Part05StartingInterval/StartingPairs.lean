import Mathlib.Data.Nat.Basic

/-! Starting sizes and density bands for the strong induction. -/

namespace MMSFormal.Assembly

/-- The three ordered-set inputs still needed after ranks one through three. -/
def handPairs : List (ℕ × ℕ) := [(17,4), (19,4), (24,5)]

/-- The reductions to equal packets in the starting-size table, including
the two packets that use the rank-five fixed estimates. -/
def packetPairs : List (ℕ × ℕ) :=
  [(18,4), (26,6), (27,6), (28,6), (34,8), (36,8), (38,8),
   (39,9), (42,9), (42,10), (44,10), (45,10)]

/-- All nineteen sizes assigned to direct fixed-size certificates. -/
def fixedPairs : List (ℕ × ℕ) :=
  [(21,5), (22,5), (23,5), (25,6), (29,6), (29,7), (30,7),
   (31,7), (32,7), (33,7), (34,7), (33,8), (35,8), (37,8),
   (37,9), (38,9), (40,9), (41,10), (43,10)]

/-- Continuous bands use integer inequalities; the upper band owns the
shared endpoint n/k = 19/4. -/
abbrev LowerBand (n k : ℕ) : Prop := 11 ≤ k ∧ 2*n < 9*k
abbrev MiddleBand (n k : ℕ) : Prop := 9 ≤ k ∧ 9*k ≤ 2*n ∧ 4*n < 19*k
abbrev UpperBand (n k : ℕ) : Prop := 8 ≤ k ∧ 19*k ≤ 4*n

private theorem finiteRouting : ∀ (n : Fin 50) (k : Fin 11),
    4 ≤ k.val → 4*k.val < n.val → n.val < 5*k.val →
    ¬ LowerBand n.val k.val → ¬ MiddleBand n.val k.val → ¬ UpperBand n.val k.val →
    (n.val,k.val) ∈ handPairs ∨ (n.val,k.val) ∈ packetPairs ∨
    (n.val,k.val) ∈ fixedPairs := by decide +kernel

end MMSFormal.Assembly
