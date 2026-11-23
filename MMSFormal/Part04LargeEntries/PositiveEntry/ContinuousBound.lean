import MMSFormal.Part04LargeEntries.PositiveEntry.DisjointComparison

namespace MMSFormal.Spectral
open Finset MMS.Sampling
noncomputable section

inductive BandRow | upper | middle | lower | dense | veryLarge | veryLargeDense

structure BandThresholds where
  lo : ℝ
  hi : ℝ
  mark : ℝ
  A : ℝ
  β : ℝ
  B : ℝ
  root : ℝ

def BandRow.data : BandRow → BandThresholds
  | .upper => ⟨1/4,4/15,8/5,13/49,(1547/10000)/(4/15),13/4,385/1000⟩
  | .middle => ⟨4/15,2/7,8/5,13/49,61/100,13/4,398/1000⟩
  | .lower => ⟨2/7,8/25,8/5,13/49,63/100,13/4,419/1000⟩
  | .dense => ⟨8/25,1/3,8/5,13/49,63/100,3,402/1000⟩
  | .veryLarge => ⟨4/15,8/25,39/20,135/1000,(1547/10000)/(8/25),13/4,305/1000⟩
  | .veryLargeDense => ⟨8/25,1/3,39/20,122/1000,(1547/10000)/(1/3),3,280/1000⟩

private structure BandReady (d : BandThresholds) : Prop where
  pos : 0<d.mark
  interval : d.lo<d.hi
  hi : d.hi≤1/3
  a : d.A<1
  z : d.hi*d.A ≤ 1/2
  loβ : d.A ≤ d.β
  hiβ : d.β ≤ 1
  kurt : d.B=13/4 ∨ (d.B=3 ∧ 8/25 ≤ d.lo)
  left : (1+d.lo)^2/d.mark^2-d.lo ≤ d.A/(1-d.A)
  right : (1+d.hi)^2/d.mark^2-d.hi ≤ d.A/(1-d.A)
  root : (d.B-1)*(d.hi*d.A)*(1-d.hi*d.A) ≤ d.root^2 ∧ 0≤d.root
  pass : d.hi^3+(d.hi-2*d.hi^3)*(d.hi*d.A)+(d.hi-d.hi^3)*d.root < (d.β-d.A)^2/(1-d.A)

private theorem bandReady (r : BandRow) : BandReady r.data := by
  cases r <;> constructor <;> norm_num [BandRow.data]

variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- End-to-end large-coordinate exit for one continuous comparison row. The
only population-level input is a lower probability on genuine complements. -/
theorem continuous_row (P : TwoMark.Population α n k) (r : BandRow)
    (hn : n<5*k) (hlo : r.data.lo ≤ densityOdds n k) (hhi : densityOdds n k ≤ r.data.hi)
    (hm : r.data.mark≤P.M) (lb : ComplementBound P (r.data.β*densityOdds n k)) :
    (k:ℝ)/n ≤ P.F := by
  by_contra! h
  let d := r.data
  let q := densityOdds n k
  have ok := bandReady r
  have rank := P.rank
  have four := P.four
  have qq := density_range rank four hn
  have q0 : 0<q := by dsimp [q]; linarith only [qq.1]
  obtain ⟨i,hi,hM⟩ := exists_mem_eq_sup' P.nonempty P.x
  change P.M=P.x i at hM
  let a := mean (firstLoss P i)
  have ht := counterexample_rates P hi h
  have hmo : d.mark ≤ P.x i := hM ▸ hm
  have odds := first_loss_odds P hi (ok.pos.trans_le hmo)
  have acap : a ≤ d.A := odds_cap ok.pos hmo ok.interval hlo hhi odds.1 ok.a
    (odds.2.1.trans odds.2.2) ok.left ok.right
  have ke := strip_eigenvalues rank four
  have kB : 1≤d.B ∧ 3*fourthCoeff (n-1) k ≤ d.B*varianceCoeff (n-1) k ∧
      1-3*fourthCoeff (n-1) k ≤ d.B*varianceCoeff (n-1) k := by
    rcases ok.kurt with b | ⟨b,bl⟩
    · change d.B=13/4 at b
      rw [b]
      exact ⟨by norm_num,strip_kurtosis rank four hn⟩
    · change d.B=3 at b
      rw [b]
      exact ⟨by norm_num,dense_kurtosis rank four (bl.trans hlo)⟩
  have hrs : 2*q^4≤q^2 := by
    have sq := (sq_le_sq₀ q0.le (by norm_num : (0:ℝ)≤1/3)).mpr qq.2
    have z : 0≤1-2*q^2 := by linarith only [sq]
    nlinarith only [mul_nonneg (sq_nonneg q) z]
  have raw := population_upper P hi h hn (q^2) (q^4) d.B ke.1 ke.2 hrs kB.1 kB.2.1 kB.2.2
  have hs : rootTerm d.B (d.hi*d.A) ≤ d.root := Real.sqrt_le_iff.mpr ⟨ok.root.2,ok.root.1⟩
  have above := continuous_endpoint q0 hhi ok.hi ht.1.le acap ok.a ok.z ok.loβ ok.hiβ
    kB.1 hs ok.pass raw
  exact (not_lt_of_ge (complement_lower P hi lb ht.1)) above

/-- The lower bound required for complements in the positive-coordinate exit. -/
def continuousTarget (n k : ℕ) (M : ℝ) : ℝ :=
  if densityOdds n k ≤ 4/15 ∨ 39/20 ≤ M then 1547/10000
  else if densityOdds n k ≤ 2/7 then 61/100*densityOdds n k else 63/100*densityOdds n k

theorem continuous_positive (P : TwoMark.Population α n k) (hn : n<5*k)
    (hm : 8/5 ≤ P.M) (lb : ComplementBound P (continuousTarget n k P.M)) : (k:ℝ)/n ≤ P.F := by
  let q := densityOdds n k
  have range := density_range P.rank P.four hn
  change 1/4 ≤ q ∧ q ≤ 1/3 at range
  have cover (r : BandRow) (l : r.data.lo≤q) (u : q≤r.data.hi) (m : r.data.mark≤P.M)
      (le : r.data.β*q ≤ continuousTarget n k P.M) := continuous_row P r hn l u m
        (fun C hc hsize hsum => le.trans (lb C hc hsize hsum))
  by_cases upper : q ≤ 4/15
  · apply cover .upper range.1 upper hm
    change densityOdds n k ≤ _ at upper
    simp [continuousTarget,upper,BandRow.data]
    change _ ≤ 1547/10000
    dsimp [q]
    linarith only [upper]
  by_cases large : 39/20 ≤ P.M
  · by_cases d : q≤8/25
    · apply cover .veryLarge (le_of_not_ge upper) d large
      simp [continuousTarget,large,BandRow.data]
      linarith only [d]
    · apply cover .veryLargeDense (le_of_not_ge d) range.2 large
      simp [continuousTarget,large,BandRow.data]
      linarith only [range.2]
  have notUpper : ¬ (densityOdds n k≤4/15 ∨ 39/20≤P.M) := not_or.mpr ⟨upper,large⟩
  by_cases m : q≤2/7
  · apply cover .middle (le_of_not_ge upper) m hm
    simp [BandRow.data,continuousTarget,notUpper,show densityOdds n k≤2/7 from m,q]
  have u : ¬ densityOdds n k≤2/7 := m
  by_cases d : q≤8/25
  · apply cover .lower (le_of_not_ge m) d hm
    simp [BandRow.data,continuousTarget,notUpper,u,q]
  · apply cover .dense (le_of_not_ge d) range.2 hm
    simp [BandRow.data,continuousTarget,notUpper,u,q]

end
end MMSFormal.Spectral
