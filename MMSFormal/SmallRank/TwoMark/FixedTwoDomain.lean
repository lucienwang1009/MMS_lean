import MMSFormal.SmallRank.TwoMark.FixedTwoSkew
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner
import MMSFormal.SmallRank.TwoMark.TwoMarkInventory

namespace MMSFormal.TwoMark.Fixed

universe u

open MMSFormal.Certificates.LargeRoot

/-- Rational coordinate endpoints for one fixed-size rectangle. -/
structure Region where
  mLo : ℚ
  mHi : ℚ
  dLo : ℚ
  dHi : ℚ
  deriving DecidableEq

def Region.box (r : Region) (n k : ℕ) : Box :=
  ⟨k/n,k/n,1/n,1/n,r.mLo,r.mHi,r.dLo,r.dHi⟩

def Region.cell (r : Region) (n k : ℕ) (w : WitnessRow) : Cell :=
  let p : ℚ := k/n
  let t : ℚ := 1/n
  ⟨r.box n k,cutoff p t .neither,cutoff p t .maximumOnly,cutoff p t .both,w⟩

def Region.Bound (r : Region) (n k : ℕ) : Prop :=
  ∀ {α : Type u} [DecidableEq α] (P : Population α n k),
    0 < P.M+P.D → (r.mLo:ℝ) ≤ P.M ∧ P.M ≤ r.mHi →
    (r.dLo:ℝ) ≤ P.D ∧ P.D ≤ r.dHi → (k:ℝ)/n ≤ P.F

theorem Region.regular {r : Region} {n k : ℕ} (w : WitnessRow)
    (pass : (r.cell n k w).check = true) : Region.Bound.{u} r n k := by
  intro α _ P hsep hM hD
  apply (r.cell n k w).bound pass P hsep _ _ hM hD
  all_goals simp [Region.cell,Region.box]

theorem Region.skew {r : Region} {n k : ℕ} (u : ℚ) (w : WitnessRow)
    (pass : skewCheck (r.box n k) (k/n) (1/n) u w = true) : Region.Bound.{u} r n k := by
  intro α _ P hsep hM hD
  apply skew_bound _ w (k/n) (1/n) u pass P hsep _ _ _ _ hM hD
  all_goals simp [Region.box]

theorem Region.diagonal {r : Region} {n k : ℕ} (b : ℝ)
    (bounds : 0 < (r.mLo:ℝ) ∧ 0 ≤ (r.dLo:ℝ) ∧ (r.mHi:ℝ) ≤ r.dLo)
    (hc : CornerTest ((k:ℝ)/n) (1/n) r.mLo r.dLo (1547/10000) b) : Region.Bound.{u} r n k := by
  intro α _ P hsep hm hd
  exact corner P hsep (hm.2.trans (bounds.2.2.trans hd.1)) bounds.1 bounds.2.1 hm.1 hd.1 hc

theorem Region.splitM {r : Region} {n k : ℕ} (a : ℚ)
    (left : Region.Bound.{u} {r with mHi := a} n k) (right : Region.Bound.{u} {r with mLo := a} n k) : Region.Bound.{u} r n k := by
  intro α _ P hsep hm hd
  rcases le_total P.M (a:ℝ) with h | h
  · exact left P hsep ⟨hm.1,h⟩ hd
  · exact right P hsep ⟨h,hm.2⟩ hd

theorem Region.splitD {r : Region} {n k : ℕ} (a : ℚ)
    (left : Region.Bound.{u} {r with dHi := a} n k) (right : Region.Bound.{u} {r with dLo := a} n k) : Region.Bound.{u} r n k := by
  intro α _ P hsep hm hd
  rcases le_total P.D (a:ℝ) with h | h
  · exact left P hsep hm ⟨hd.1,h⟩
  · exact right P hsep hm ⟨h,hd.2⟩

theorem region_inventory (r : Inventory.Row) (q : Region) {n' k' : ℕ}
    (htag : r.scope = .fixed n' k') (hsep : 0 < r.mLo+r.dLo)
    (heq : q = Region.mk (r.mLo/1000) (r.mHi/1000) (r.dLo/1000) (r.dHi/1000))
    (cert : Region.Bound.{u} q n' k')
    {α : Type u} [DecidableEq α] {n k} (P : Population α n k)
    (hs : r.scope.applies n k) (h : r.contains P.M P.D) : (k:ℝ)/n ≤ P.F := by
  subst q
  rw [htag] at hs
  obtain ⟨rfl,rfl⟩ := hs
  obtain ⟨hm,hm',hd,hd'⟩ := h
  have pos : 0 < P.M+P.D := by
    have : (0:ℝ) < r.mLo+r.dLo := by exact_mod_cast hsep
    linarith
  apply cert P pos
  · simpa using And.intro hm hm'
  · simpa using And.intro hd hd'

end MMSFormal.TwoMark.Fixed
