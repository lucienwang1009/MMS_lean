import MMSFormal.Part03Sampling.Conditioning.TwoMarkPopulation

namespace MMSFormal.CoordinateCover

structure Rect where
  left : ℚ
  right : ℚ
  bottom : ℚ
  top : ℚ

def Rect.contains (r : Rect) (M D : ℝ) : Prop :=
  (r.left:ℝ) ≤ M ∧ M ≤ r.right ∧ (r.bottom:ℝ) ≤ D ∧ D ≤ r.top

private def enclosed (a b : Rect) : Bool :=
  decide (b.left ≤ a.left ∧ a.right ≤ b.right ∧ b.bottom ≤ a.bottom ∧ a.top ≤ b.top)

private def firstCut (lo hi : ℚ) (ts : List ℚ) := ts.find? (fun q => decide (lo < q ∧ q < hi))

/-- Every accepted closed box is contained in a single recorded rectangle
or is the union of two accepted closed boxes with a shared boundary. -/
def verify (tiles : List Rect) (a : Rect) : ℕ → Bool
  | 0 => tiles.any (enclosed a)
  | k+1 => tiles.any (enclosed a) ||
    match firstCut a.left a.right (tiles.flatMap fun t => [t.left,t.right]) with
    | some q => verify tiles { a with right := q } k && verify tiles { a with left := q } k
    | none =>
      match firstCut a.bottom a.top (tiles.flatMap fun t => [t.bottom,t.top]) with
      | some q => verify tiles { a with top := q } k && verify tiles { a with bottom := q } k
      | none => false

theorem verify_sound (tiles : List Rect) (a : Rect) (fuel : ℕ) {M D : ℝ}
    (h : verify tiles a fuel = true) (point : a.contains M D) :
    ∃ b ∈ tiles, b.contains M D := by
  have direct (q : Rect) (p : q.contains M D) (h : tiles.any (enclosed q) = true) :
      ∃ b ∈ tiles, b.contains M D := by
    obtain ⟨b,hb,inc⟩ := List.any_eq_true.mp h
    simp only [enclosed,decide_eq_true_eq] at inc
    refine ⟨b,hb,?_⟩
    exact ⟨((Rat.cast_le (K:=ℝ)).mpr inc.1).trans p.1,p.2.1.trans ((Rat.cast_le (K:=ℝ)).mpr inc.2.1),
      ((Rat.cast_le (K:=ℝ)).mpr inc.2.2.1).trans p.2.2.1,p.2.2.2.trans ((Rat.cast_le (K:=ℝ)).mpr inc.2.2.2)⟩
  induction fuel generalizing a with
  | zero => exact direct a point h
  | succ n ih =>
    simp only [verify,Bool.or_eq_true] at h
    rcases h with h | h
    · exact direct a point h
    split at h
    · rename_i q heq
      simp only [Bool.and_eq_true] at h
      rcases le_total M (q:ℝ) with low | high
      · exact ih _ h.1 ⟨point.1,low,point.2.2⟩
      · exact ih _ h.2 ⟨high,point.2⟩
    · split at h
      · rename_i q heq
        simp only [Bool.and_eq_true] at h
        rcases le_total D (q:ℝ) with low | high
        · exact ih _ h.1 ⟨point.1,point.2.1,point.2.2.1,low⟩
        · exact ih _ h.2 ⟨point.1,point.2.1,high,point.2.2.2⟩
      · contradiction

/-- The support intervals are those of the re-centered unmarked sample.
The cap on the opposite signed extremum is already an uncentered cap. -/
def oneBox (mark : Option (ℚ × ℚ)) (lo hi : ℚ) : Rect :=
  match mark with
  | none => ⟨0,hi,0,-lo⟩
  | some (a,b) => if 0 ≤ a then ⟨a,b,0,-lo⟩ else ⟨0,hi,-b,-a⟩

theorem unmarked_support {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : TwoMark.Population α n k) {lo hi : ℚ}
    (box : (oneBox none lo hi).contains P.M P.D) :
    ∀ i ∈ P.s, (lo:ℝ) ≤ P.x i ∧ P.x i ≤ hi := by
  simp only [oneBox,Rect.contains,Rat.cast_zero,Rat.cast_neg] at box
  intro i hi'
  have lower : -P.D ≤ P.x i := by simpa [TwoMark.Population.D] using Finset.inf'_le P.x hi'
  exact ⟨by linarith only [box.2.2.2,lower],(Finset.le_sup' P.x hi').trans box.2.1⟩

theorem marked_bounds {a b lo hi : ℚ} {M D : ℝ}
    (box : (oneBox (some (a,b)) lo hi).contains M D) :
    if 0 ≤ a then (a:ℝ) ≤ M ∧ M ≤ b ∧ D ≤ -(lo:ℝ)
    else (a:ℝ) ≤ -D ∧ -D ≤ b ∧ M ≤ hi := by
  split <;> rename_i sign
  · simp [oneBox,Rect.contains,sign] at box
    exact ⟨box.1,box.2.1,box.2.2.2⟩
  · simp [oneBox,Rect.contains,sign] at box
    exact ⟨by linarith only [box.2.2.2],by linarith only [box.2.2.1],box.2.1⟩

end MMSFormal.CoordinateCover
