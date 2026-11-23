import MMSFormal.SmallRank.FixedPairs.Spectral.Fixed
import MMSFormal.Part04LargeEntries.DominantComplement
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedDomain

namespace MMSFormal.Spectral
open Finset MMS.Sampling MMS37.Population
open MomentTwelve.Archive
open private no_mark from MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner
noncomputable section

/-- Locate the original bounded-complement row by the remaining size and rank. -/
private def complementRow (r : FixedCase) : Option FixedRow :=
  complementRows.find? (fun e => e.n == r.n-r.k && e.k == r.k)

set_option maxRecDepth 100000 in
theorem complement_in_fixed {e : FixedRow} (h : e∈complementRows) : e∈fixedRows := by
  have eq : fixedRows.filter (fun t => decide (t.n≤4*t.k)) = complementRows := by rfl
  rw [←eq] at h
  exact (List.mem_filter.mp h).1

private def handTest (r : FixedCase) : Prop :=
  let m := r.n-r.k
  0<r.k ∧ r.k<m ∧ 4≤m ∧ 0<(r.lower:ℝ) ∧ (r.lower:ℝ)≤1 ∧
  3*fourthCoeff m r.k*r.lower ≤ 4641/10000*varianceCoeff m r.k ∧
  (1-3*fourthCoeff m r.k)*r.lower ≤ 4641/10000*varianceCoeff m r.k

private def boundedTest (r : FixedCase) (e : FixedRow) : Prop :=
  e.n=r.n-r.k ∧ e.k=r.k ∧ e.mark=none ∧ e.lo = -e.hi ∧ r.lower≤e.target ∧
  0<e.k ∧ e.k<e.n ∧ 3≤e.n ∧ 0<(e.hi:ℝ) ∧ 0≤(r.lower:ℝ) ∧
  (r.lower:ℝ)≤(e.k:ℝ)/e.n ∧ (r.lower:ℝ)≤1-(e.k:ℝ)/e.n ∧
  Complement.dominantTest e.n e.k e.hi r.lower false ∧
  Complement.dominantTest e.n e.k e.hi r.lower true

private def rowTest (r : FixedCase) : Prop :=
  match complementRow r with
  | none => handTest r
  | some e => boundedTest r e

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem complement_tests (r : FixedCase) (hr : r∈fixedCases) : rowTest r := by
  simp only [fixedCases,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change boundedTest _ f19k6r0
    norm_num [boundedTest,f19k6r0,Complement.dominantTest,OneMark.energy,varianceCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change boundedTest _ f22k7r0
    norm_num [boundedTest,f22k7r0,Complement.dominantTest,OneMark.energy,varianceCoeff]
  · change boundedTest _ f23k7r0
    norm_num [boundedTest,f23k7r0,Complement.dominantTest,OneMark.energy,varianceCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
  · change handTest _
    norm_num [handTest,varianceCoeff,fourthCoeff]
variable {α : Type*} [DecidableEq α]

private theorem hand_complement (r : FixedCase) (ok : handTest r) (S : Finset α) (x : α → ℝ)
    (m : S.card=r.n-r.k) (ht : 0≤∑ i∈S,x i) : (r.lower:ℝ) ≤ success S r.k x := by
  obtain ⟨kpos,km,big,L,L1,g1,g2⟩ := ok
  rw [success_eq_branchProb,branchProb_recenter]
  apply no_mark S (center S x) (by omega) kpos (by omega) (center_sum S x (by omega))
    (by simpa only [zero_add] using div_nonneg (mul_nonneg (Nat.cast_nonneg r.k) ht) (Nat.cast_nonneg S.card))
    L L1 <;> simpa only [m] using ‹_›

/-- The small-coordinate inputs use the original no-mark certificate on
the centered and normalized complement. The two Cantelli boundary comparisons
then extend the conclusion to every positive-total complement of that size. -/
theorem fixed_complement_of_matching_checks (r : FixedCase) (hr : r∈fixedCases)
    (P : TwoMark.Population α r.n r.k)
    (minorant : ∀ e ∈ complementRows, e.k = r.k → ∀ x : ℝ,
      TwoMark.Archive.value e.omitted x ≤ e.scale * (if 0 ≤ x then 1 else 0))
    (score : ∀ e∈complementRows, e.k = r.k → MomentTwelve.Fixed.ScoreBound e) : ComplementBound P r.lower := by
  intro S _ hs ht
  have test := complement_tests r hr
  cases hx : complementRow r with
  | none =>
    simp only [rowTest,hx] at test
    exact hand_complement r test S P.x hs ht.le
  | some e =>
    simp only [rowTest,hx] at test
    have he : e∈complementRows := List.mem_of_find?_eq_some hx
    have hfull := complement_in_fixed he
    have pars := MomentTwelve.Fixed.parameters e hfull
    obtain ⟨cn,ck,empty,lo,lt,hk,km,hm,ch,T,mass,mass',neg,pos⟩ := test
    have size : S.card=e.n := hs.trans cn.symm
    apply le_trans ?_ (le_of_eq (congrArg (fun j => success S j P.x) ck))
    apply Complement.from_box S P.x hk (size ▸ km) (size ▸ hm) ch T
      ⟨size ▸ mass,size ▸ mass'⟩ (fun b => by rw [size]; cases b <;> assumption) _ ht.le
    intro y hsum unit support
    have nrm : powerSum y S 2 = MomentTwelve.Fixed.totalEnergy e := by
      rw [MomentTwelve.Fixed.energy_eq]
      rw [size] at unit
      have ne : varianceCoeff e.n e.k ≠ 0 := by intro z; simp [z] at unit
      apply (eq_div_iff ne).mpr
      simpa [powerSum,mul_comm] using unit
    apply (Rat.cast_le (K:=ℝ)).mpr lt |>.trans
    apply MomentTwelve.Fixed.unmarked_bound e empty S y size hsum nrm _ (by omega) km.le
      pars.2.2.1 pars.2.2.2.1 (minorant e he ck) (score e he ck)
    intro i hi
    simpa only [lo,Rat.cast_neg] using support i hi

end
end MMSFormal.Spectral
