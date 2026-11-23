import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootScore
import MMSFormal.Part03Sampling.ConditionalMoments

namespace MMSFormal.Certificates.LargeRoot
open Finset MMS.Sampling MMS37.Population
noncomputable section
variable {α : Type*} [DecidableEq α]

def Marks.count : Marks → ℕ
  | .neither => 0
  | .minimumOnly | .maximumOnly => 1
  | .both => 2

def Marks.shift (M D : ℝ) : Marks → ℝ
  | .neither => 0
  | .minimumOnly => -D
  | .maximumOnly => M
  | .both => M-D

theorem Marks.count_le (j : Marks) : j.count ≤ 2 := by cases j <;> decide

/-- The without-replacement coefficients in physical population units. -/
theorem branchParameters_physical (n k : ℕ) (hn : 6 ≤ n) (hk : 2 ≤ k)
    (M D : ℝ) (j : Marks) :
    let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
    let V := n-2
    let l := k-j.count
    u.mean = j.shift M D + (l:ℝ)*(D-M)/V ∧
    u.varianceFactor = varianceCoeff V l ∧ u.h = fourthCoeff V l ∧
    u.skewFactor = ((V:ℝ)-2*l)/((V:ℝ)-2) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let V : ℝ := (n-2 : ℕ)
  let l : ℝ := (k-j.count : ℕ)
  have hV : V = n-2 := Nat.cast_sub (by omega)
  have hl : l = k-j.count := Nat.cast_sub ((Marks.count_le j).trans hk)
  have hV' : 1-2*(1/(n:ℝ)) = V/n := by rw [hV]; field_simp <;> ring
  have hl' : (k:ℝ)/n-j.count*(1/(n:ℝ))= l/n := by rw [hl]; ring
  have hs : (V/(n:ℝ))-(l/n)=(V-l)/n := by ring
  have hscale (a b : ℝ) : (a/n)/(b/n)=a/b := div_div_div_cancel_right₀ hN.ne' a b
  have hprod (a b c d : ℝ) : ((a/n)*(b/n))/((c/n)*(d/n)) = (a*b)/(c*d) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀ (by positivity : (n:ℝ)*n ≠ 0)]
  cases j <;> (
    simp only [branchParameters, varianceCoeff, fourthCoeff, Marks.count, Marks.shift, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hl' ⊢
    rw [hV',hl',hs]
    change _ = _ + l*(D-M)/V ∧ _ = l*(V-l)/(V*(V-1)) ∧
      _ = (l-1)*(V-l-1)/((V-2)*(V-3)) ∧ _ = (V-2*l)/(V-2)
    rw [show (V/(n:ℝ)) - 1/n = (V-1)/n by ring,
      show (l/(n:ℝ)) - 1/n = (l-1)/n by ring,
      show ((V-l)/(n:ℝ)) - 1/n = (V-l-1)/n by ring,
      show (V/(n:ℝ)) - 2*(1/n) = (V-2)/n by ring,
      show (V/(n:ℝ)) - 3*(1/n) = (V-3)/n by ring,
      show (V-l)/(n:ℝ) - l/n = (V-2*l)/n by ring,
      show l/(n:ℝ)*(D-M) = (l*(D-M))/n by ring, hscale, hprod, hprod, hscale]
    exact ⟨rfl,rfl,rfl,rfl⟩)

/-- Conditioning on whether one distinguished label belongs to the sample. -/
theorem branchProb_insert (s : Finset α) (r : ℕ) (hr : r+1 ≤ s.card)
    (x : α → ℝ) (d : ℝ) {i : α} (hi : i ∉ s) :
    branchProb (insert i s) (r+1) x d =
      (1-((r:ℝ)+1)/(s.card+1))*branchProb s (r+1) x d +
      (((r:ℝ)+1)/(s.card+1))*branchProb s r x (d+x i) := by
  have hstar : ((s.card:ℝ)+1)*(s.card.choose r:ℝ) =
      ((s.card+1).choose (r+1):ℝ)*((r:ℝ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq s.card r
  have hpas : ((s.card+1).choose (r+1):ℝ) =
      (s.card.choose r:ℝ)+s.card.choose (r+1) := by exact_mod_cast Nat.choose_succ_succ _ _
  have hA : (s.card.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r ≤ s.card)).ne'
  have hB : (s.card.choose (r+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hC : ((s.card+1).choose (r+1):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : r+1 ≤ s.card+1)).ne'
  have hN : ((s.card:ℝ)+1) ≠ 0 := by positivity
  have hfrac : ((r:ℝ)+1)/(s.card+1) = (s.card.choose r:ℝ)/((s.card+1).choose (r+1):ℝ) := by
    apply (div_eq_div_iff hN hC).2; linarith only [hstar]
  have hrest : 1-((r:ℝ)+1)/(s.card+1) = (s.card.choose (r+1):ℝ)/((s.card+1).choose (r+1):ℝ) := by
    rw [hfrac]; field_simp; linarith only [hpas]
  rw [hrest,hfrac]
  unfold branchProb
  rw [card_insert_of_notMem hi,branchCount_insert s r x d hi]
  field_simp

/-- One residual centered slice represents all four marked sampling branches. -/
structure ResidualFrame (α : Type*) [DecidableEq α] (n k : ℕ) (M D F : ℝ) where
  s : Finset α
  y : α → ℝ
  card_eq : s.card = n-2
  centered : ∑ i ∈ s, y i=0
  norm_eq : powerSum y s 2 = energy ((k:ℝ)/n) (1/(n:ℝ)) M D
  success_eq : F = Marks.total (fun j =>
    let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
    u.mass*branchProb s (k-j.count) y u.mean)

end
end MMSFormal.Certificates.LargeRoot
