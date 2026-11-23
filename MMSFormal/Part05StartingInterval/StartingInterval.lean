import MMSFormal.Part05StartingInterval.FixedPairs.EightPairs
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.LargestRectangle
import MMSFormal.Part05StartingInterval.Continuous.DensityRanges
import MMSFormal.Part02MainResults.Grouping

namespace MMSFormal.Edition24
open Finset MMS
open private finiteRouting from MMSFormal.Part05StartingInterval.StartingPairs
open private slab_cover from MMSFormal.Part05StartingInterval.LowerSlabs

private theorem normalized {α : Type*} [DecidableEq α] {n k : ℕ} (hk : 2 ≤ k) (hn : 4*k < n)
    (H : ∀ P : TwoMark.Population α n k, (k:ℝ)/n ≤ P.F) : Star α n k := by
  apply star_of_normalized (by omega) (by omega)
  intro s hs x hz hv
  let P : TwoMark.Population α n k := ⟨s,x,hs,card_pos.mp (by omega),hz,hv,hk,hn⟩
  simpa only [P,TwoMark.Population.F,hs] using H P

private theorem finite_cases {n k : ℕ} (hs : n < 50) (hj : k < 11) (hrank : 4 ≤ k)
    (hl : 4*k < n) (hr : n < 5*k) (low : ¬ Assembly.LowerBand n k)
    (mid : ¬ Assembly.MiddleBand n k) (top : ¬ Assembly.UpperBand n k) :
    (n,k) ∈ Assembly.handPairs ∨ (n,k) ∈ Assembly.packetPairs ∨ (n,k) ∈ Assembly.fixedPairs :=
  finiteRouting ⟨n,hs⟩ ⟨k,hj⟩ hrank hl hr low mid top

private theorem lower {α : Type*} [DecidableEq α] {n k : ℕ} (P : LowerBand.Population α n k)
    (ih : Smaller α n) : (k:ℝ)/n ≤ P.F := by
  by_cases neg : 46/25 ≤ P.D
  · exact OneMark.negative_lower P.toTwoMark P.sampling_bounds.1.1 neg
  have smallD := (lt_of_not_ge neg).le
  by_cases pos : P.M ≤ 8/5
  · by_cases omission : P.M ≤ 5/4 ∧ 3/2 ≤ P.D
    · exact uniform_omission .lower P.toTwoMark ih P.rank P.sampling_bounds.1.1
        P.sampling_bounds.1.2 omission.1 omission.2 (by change P.D ≤ 184/100; linarith)
    obtain ⟨j,hM⟩ := slab_cover P.M_nonneg pos
    rcases le_total P.D j.edges.2.2 with low | above
    · apply lower16 P j hM low
      by_contra! high
      apply omission
      cases j <;> norm_num [LowerBand.Slab.edges,LowerBand.Slab.containsM] at hM low <;>
        constructor <;> linarith [hM.2]
    cases j with
    | first | second =>
      exfalso
      apply omission
      norm_num [LowerBand.Slab.edges,LowerBand.Slab.containsM] at hM above
      constructor <;> linarith [hM.2]
    | third => exact first_inductive_population P ih hM.1 hM.2 above
    | fourth => exact Second.second_inductive_population P ih hM.1 hM.2 above
    | fifth => exact Largest.inductive_population P ih hM ⟨above,smallD⟩
  · have hk := P.rank
    have hn := P.density
    exact Spectral.continuous_positive P.toTwoMark (by omega) (lt_of_not_ge pos).le
      (Regional.continuous_complement P.toTwoMark (by omega) (by omega))

/-- Each packet size is an integer multiple of an admissible smaller size. -/
private theorem packet_of_smaller {α : Type*} [DecidableEq α] {n k : ℕ}
    (mem : (n,k) ∈ Assembly.packetPairs) (ih : Smaller α n) : Star α n k := by
  let fits (w : ℕ × ℕ) (d : ℕ) := decide (0 < d ∧ 0 < w.2/d ∧
    4*(w.2/d) ≤ w.1/d ∧ w.1/d < w.1 ∧ (w.1/d)*d = w.1 ∧ (w.2/d)*d = w.2)
  have table : Assembly.packetPairs.all (fun w => [2,3,4,5].any (fits w)) = true := by decide +kernel
  obtain ⟨d,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ mem)
  obtain ⟨hd,hk,admissible,smaller,hn,hs⟩ := of_decide_eq_true ok
  have reduced := ih smaller hk admissible
  simpa only [hn,hs] using star_packets hk (by omega) hd reduced

/-- The 24-page route with its small-rank starting strip supplied explicitly. -/
theorem star_of_small_rank {α : Type*} [DecidableEq α]
    (base : ∀ {v j : ℕ}, 0 < j → j ≤ 7 → 4*j < v → v < 5*j → Star α v j)
    {n k : ℕ} (hk : 0 < k) (hn : 4*k ≤ n) : Star α n k := by
  apply star_of_inductive_strip base _ hk hn
  intro v j rank hl hr ih
  by_cases lo : Assembly.LowerBand v j
  · apply star_of_normalized (by omega) (by omega)
    intro s hs x hz hv
    let P : LowerBand.Population α v j :=
      ⟨s,x,hs,card_pos.mp (by omega),hz,hv,lo.1,hl,lo.2.le⟩
    simpa only [P,LowerBand.Population.F,hs] using lower P ih
  by_cases mid : Assembly.MiddleBand v j
  · exact normalized (by omega) hl (fun P => middle_population P hr mid ih)
  by_cases upper : Assembly.UpperBand v j
  · exact normalized (by omega) hl (fun P => upper_population P hr upper ih)
  have rank' : j < 11 := by unfold Assembly.LowerBand Assembly.MiddleBand Assembly.UpperBand at *; omega
  rcases finite_cases (by omega) rank' (by omega) hl hr lo mid upper with hand | pack | fixed
  · have onlySmall : Assembly.handPairs.all (fun w => decide (w.2 ≤ 7)) = true := by decide
    have h : j ≤ 7 := of_decide_eq_true (List.all_eq_true.mp onlySmall (v,j) hand)
    omega
  · exact packet_of_smaller pack ih
  · have table : Assembly.fixedPairs.filter (fun v => decide (8 ≤ v.2)) = Sextic.Fixed.sizes := by decide +kernel
    have size : (v,j) ∈ Sextic.Fixed.sizes := table ▸ List.mem_filter.mpr ⟨fixed,by simpa using rank⟩
    exact normalized (by omega) hl (fun P => FixedEight.certified_population P size ih)

end MMSFormal.Edition24
