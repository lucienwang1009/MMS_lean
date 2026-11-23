import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootSlice
import MMSFormal.Part05StartingInterval.DensityRanges.PopulationBase

namespace MMSFormal.Certificates.LargeRoot
open Finset MMS.Sampling MMS37.Population MMSFormal.LowerBand
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ}

private theorem slice_insert (s : Finset α) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ s.card)
    (x : α → ℝ) (d : ℝ) {i : α} (hi : i ∉ s) :
    branchProb (insert i s) k x d =
      (1-(k:ℝ)/(s.card+1))*branchProb s k x d +
      ((k:ℝ)/(s.card+1))*branchProb s (k-1) x (d+x i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using branchProb_insert s r hk' x d hi

private theorem two_weights (s : Finset α) (hc : s.card=n-2)
    (hk : 2 ≤ k) (hs : k+2 ≤ n) (x : α → ℝ) (a b : α)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (M D : ℝ)
    (hM : x a=M) (hD : x b= -D) :
    success (insert a (insert b s)) k x =
      Marks.total (fun j => (branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j).mass *
        branchProb s (k-j.count) x (j.shift M D)) := by
  have ha' : a ∉ insert b s := by simpa [hab] using ha
  have hs' : (insert b s).card = s.card+1 := card_insert_of_notMem hb
  have h1 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h2 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hden : 1-1/(n:ℝ) = (n-1)/n := by field_simp
  have hsN : ((insert b s).card:ℝ)+1=n := by
    exact_mod_cast (show (insert b s).card+1 = n by omega)
  have hsn : (s.card:ℝ)+1=n-1 := by rw [hc,Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hkm : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [success_eq_branchProb,slice_insert _ k (by omega) (by omega) x 0 ha',
      slice_insert _ k (by omega) (by omega) x 0 hb, zero_add,zero_add,
      slice_insert _ (k-1) (by omega) (by omega) x (x a) hb, hsN,hsn,hkm,hM,hD]
  simp only [Marks.total, branchParameters, Marks.count,Marks.shift,Nat.sub_zero,zero_add,
    Nat.sub_sub,Nat.reduceAdd]
  rw [hden]
  simp only [← sub_eq_add_neg]
  field_simp <;> ring

private theorem energy_physical (n k : ℕ) (hk : 0 < k) (hkn : k+2 ≤ n) (M D : ℝ) :
    energy ((k:ℝ)/n) (1/(n:ℝ)) M D =
      1/varianceCoeff n k - M^2 - D^2 - (M-D)^2/(n-2) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hNK : (n:ℝ)-k ≠ 0 := by
    have : (k:ℝ)<n := by exact_mod_cast (show k<n by omega)
    linarith
  unfold energy varianceCoeff
  rw [show 1-1/(n:ℝ) = (n-1)/n by field_simp,
    show 1-(k:ℝ)/n = (n-k)/n by field_simp,
    show 1-2*(1/(n:ℝ)) = (n-2)/n by field_simp]
  simp only [div_div, div_mul_div_comm]
  field_simp <;> ring

def supportA (t M D : ℝ) : ℝ := M-(D-M)*t/(1-2*t)
def supportB (t M D : ℝ) : ℝ := D+(D-M)*t/(1-2*t)

/-- Remove actual labels attaining the two extrema. Branch weights and recentered
moments are computed for the uniform sample, including ties at zero. -/
theorem twoMarkFrame (P : MMSFormal.TwoMark.Population α n k) (hsep : 0 < P.M+P.D) :
    ∃ f : ResidualFrame α n k P.M P.D P.F, ∀ i ∈ f.s,
      -supportB (1/(n:ℝ)) P.M P.D ≤ f.y i ∧ f.y i ≤ supportA (1/(n:ℝ)) P.M P.D := by
  obtain ⟨a,ha,haM⟩ := exists_mem_eq_sup' P.nonempty P.x
  obtain ⟨b,hb,hbD⟩ := exists_mem_eq_inf' P.nonempty P.x
  have hM : P.x a=P.M := haM.symm
  have hD : P.x b= -P.D := by simpa [MMSFormal.TwoMark.Population.D] using hbD.symm
  have hab : a ≠ b := by
    intro he
    rw [he,hD] at hM
    linarith
  let s := (P.s.erase a).erase b
  have hba : b ∈ P.s.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hbs : b ∉ s := notMem_erase _ _
  have has : a ∉ s := by simp [s,hab]
  have hsu : insert a (insert b s)=P.s := by simp [s,insert_erase hba,insert_erase ha]
  have hc : s.card=n-2 := by simp [s,card_erase_of_mem hba,card_erase_of_mem ha,P.size,Nat.sub_sub]
  have hk := P.rank
  have hn := P.four
  have hspos : 0 < s.card := by omega
  have has' : a ∉ insert b s := by simpa [hab] using has
  have sumR : (∑ i ∈ s,P.x i)=P.D-P.M := by
    have hz := P.centered
    rw [← hsu, sum_insert has',sum_insert hbs,hM,hD] at hz
    linarith
  let y := center s P.x
  have hunit : powerSum P.x P.s 2 = 1/varianceCoeff n k := by
    have hu := P.unitVariance
    rw [P.size] at hu
    have hv : varianceCoeff n k ≠ 0 := by intro he; simp [he] at hu
    exact (eq_div_iff hv).mpr (by simpa [powerSum,mul_comm] using hu)
  have hnorm : powerSum y s 2=energy ((k:ℝ)/n) (1/(n:ℝ)) P.M P.D := by
    have htot : powerSum P.x P.s 2 = P.M^2+P.D^2+powerSum P.x s 2 := by
      rw [← hsu]; simp only [powerSum,sum_insert has',sum_insert hbs,hM,hD]; ring
    rw [energy_physical n k (by omega) (by omega),← hunit,htot,center_sq _ _ hspos,sumR,hc,
      Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have hbound (i : α) (hi : i ∈ s) :
      -supportB (1/(n:ℝ)) P.M P.D ≤ y i ∧ y i ≤ supportA (1/(n:ℝ)) P.M P.D := by
    have hmem := mem_of_mem_erase (mem_of_mem_erase hi)
    have hl : -P.D ≤ P.x i := by simpa [MMSFormal.TwoMark.Population.D] using P.s.inf'_le P.x hmem
    have hu : P.x i ≤ P.M := P.s.le_sup' P.x hmem
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn2 : (n:ℝ)-2 ≠ 0 := by
      have : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
      linarith
    have hshift : (P.D-P.M)*(1/(n:ℝ))/(1-2*(1/(n:ℝ))) = (P.D-P.M)/(n-2) := by
      rw [show 1-2*(1/(n:ℝ)) = (n-2)/n by field_simp]
      field_simp
    simp only [y,center,sumR,hc,Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_ofNat,
      supportA,supportB,hshift]
    constructor <;> linarith
  refine ⟨⟨s,y,hc,center_sum _ _ hspos,hnorm,?_⟩,hbound⟩
  have hw := two_weights s hc (by omega : 2 ≤ k) (by omega) P.x a b has hbs hab P.M P.D hM hD
  rw [hsu] at hw
  refine hw.trans ?_
  congr 1
  funext j
  congr 1
  rw [branchProb_recenter, (branchParameters_physical n k (by omega) (by omega) P.M P.D j).1,
    hc,sumR]

theorem residualFrame_supported (P : Population α n k) (hsep : 0 < P.M+P.D) :
    ∃ f : ResidualFrame α n k P.M P.D P.F, ∀ i ∈ f.s,
      -supportB (1/(n:ℝ)) P.M P.D ≤ f.y i ∧ f.y i ≤ supportA (1/(n:ℝ)) P.M P.D :=
  twoMarkFrame P.toTwoMark hsep

end
end MMSFormal.Certificates.LargeRoot
