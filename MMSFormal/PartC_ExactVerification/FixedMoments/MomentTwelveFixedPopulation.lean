import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedControls

namespace MMSFormal.MomentTwelve.Fixed
open Finset MMS.Sampling Archive
open OneMark (ResidualFrame mean energy)
open TwoMark.Archive (value)

def totalEnergy (r : FixedRow) : ℚ :=
  1 / ((r.k:ℚ)*((r.n:ℚ)-r.k) / ((r.n:ℚ)*((r.n:ℚ)-1)))

def delta (r : FixedRow) : ℚ := -(1+1/((r.n-1:ℕ):ℚ))

def slope (r : FixedRow) (included : Bool) : ℚ :=
  (if included then 1 else 0) -
    ((if included then r.k-1 else r.k:ℕ):ℚ)/((r.n-1:ℕ):ℚ)

def density (r : FixedRow) : ℚ := (r.k:ℚ)/r.n

def terms (r : FixedRow) : List Atom :=
  match r.mark with
  | none => branchTerms r.n r.k r.omitted 0 (totalEnergy r) 0
  | some _ =>
    scaleTerms (1-density r) (branchTerms (r.n-1) r.k r.omitted (slope r false) (totalEnergy r) (delta r)) ++
    scaleTerms (density r) (branchTerms (r.n-1) (r.k-1) r.selected (slope r true) (totalEnergy r) (delta r))

def headLo (r : FixedRow) : ℚ := (r.mark.getD (0,0)).1
def headHi (r : FixedRow) : ℚ := (r.mark.getD (0,0)).2

theorem bounded (r : FixedRow) (h₀ : r.omitted.length ≤ 13) (h₁ : r.selected.length ≤ 13) :
    ControlsBounded (terms r) := by
  have scale {ts : List Atom} (c : ℚ) (h : ControlsBounded ts) : ControlsBounded (scaleTerms c ts) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h f hf
  unfold terms
  split
  · exact branch_bounded _ _ _ _ _ _ h₀
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact scale _ (branch_bounded _ _ _ _ _ _ h₀) _ h
    · exact scale _ (branch_bounded _ _ _ _ _ _ h₁) _ h

theorem energy_eq (r : FixedRow) : (totalEnergy r:ℝ) = 1/varianceCoeff r.n r.k := by
  simp [totalEnergy,varianceCoeff]

theorem mark_energy (r : FixedRow) (x : ℝ) : ((totalEnergy r:ℝ)+(delta r:ℝ)*x^2) = energy r.n r.k x := by
  rw [energy_eq]
  simp only [delta,energy]
  push_cast
  ring

theorem mark_mean (r : FixedRow) (x : ℝ) (b : Bool) : (slope r b:ℝ)*x = mean r.n r.k x b := by
  cases b <;> simp [slope,mean] <;> ring

theorem density_eq (r : FixedRow) : (density r:ℝ) = (r.k:ℝ)/r.n := by simp [density]

def ScoreBound (r : FixedRow) : Prop :=
  ∀ (x : ℝ) (z : Fin 4 → ℝ), (headLo r:ℝ) ≤ x ∧ x ≤ (headHi r:ℝ) →
    (∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ (r.hi:ℝ)) →
    (r.target:ℝ) * (r.scale:ℝ) ≤ evalTerms (terms r) x (sym z)

/-- A fixed marked certificate applies to the two branches of its real marked
population. All polynomial and numerical obligations are explicit in this bridge. -/
theorem marked_bound {α : Type*} [DecidableEq α] (r : FixedRow) (a b : ℚ)
    (which : r.mark = some (a,b)) {x F : ℝ} (f : ResidualFrame α r.n r.k x F)
    (hr : (a:ℝ) ≤ x ∧ x ≤ b) (hs : ∀ i ∈ f.s, (r.lo:ℝ) ≤ f.y i ∧ f.y i ≤ r.hi)
    (hn : 13 ≤ r.n) (hk : r.k < r.n) (positive : 0 < r.scale)
    (deg : ∀ v : Bool, (if v then r.selected else r.omitted).length ≤ 13)
    (minorant : ∀ (v : Bool) x, value (if v then r.selected else r.omitted) x ≤
      (r.scale:ℝ)*(if 0 ≤ x then 1 else 0)) (score : ScoreBound r) : (r.target:ℝ) ≤ F := by
  apply frame_bound f (fun v => if v then r.selected else r.omitted) (scale := (r.scale:ℝ))
    (by exact_mod_cast positive) hn hk deg minorant hs
  intro z hz
  have bound := score x z (by simpa [headLo,headHi,which] using hr) hz
  have app (ts us : List Atom) : evalTerms (ts++us) x (sym z) =
      evalTerms ts x (sym z) + evalTerms us x (sym z) := by simp [evalTerms]
  simpa only [terms,which,app,eval_scale,branch_semantics,mark_energy,mark_mean,Rat.cast_sub,Rat.cast_one,
    density_eq, Bool.false_eq_true, if_false, if_true] using bound

/-- Zero-mark input, applicable to the original or the complement population
whenever its centered sample has the specified squared norm. -/
theorem unmarked_bound {α : Type*} [DecidableEq α] (r : FixedRow) (which : r.mark = none)
    (S : Finset α) (y : α → ℝ) (hc : S.card = r.n)
    (h0 : ∑ i ∈ S, y i = 0) (norm : powerSum y S 2 = totalEnergy r)
    (support : ∀ i ∈ S, (r.lo:ℝ) ≤ y i ∧ y i ≤ r.hi) (hn : 12 ≤ r.n) (hk : r.k ≤ r.n)
    (positive : 0 < r.scale) (deg : r.omitted.length ≤ 13)
    (minorant : ∀ x, value r.omitted x ≤ (r.scale:ℝ)*(if 0 ≤ x then 1 else 0))
    (score : ScoreBound r) : (r.target:ℝ) ≤ success S r.k y := by
  apply zero_bound S y r.omitted (by exact_mod_cast positive) (by omega) (by omega)
    h0 norm deg minorant support
  intro z hz
  have lower := score 0 z (by simp [headLo,headHi,which]) hz
  simpa [terms,which,branch_semantics,hc] using lower

end MMSFormal.MomentTwelve.Fixed
