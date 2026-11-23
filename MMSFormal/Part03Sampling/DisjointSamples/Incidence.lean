import MMSFormal.Part03Sampling.DisjointSamples.DisjointAverages
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MMSFormal.Spectral
open Finset
variable {α : Type*} [DecidableEq α]

abbrev Shell (U : Finset α) (s : ℕ) := EuclideanSpace ℝ (Layer U s)

noncomputable def restrict (U : Finset α) (s : ℕ) (f : Finset α → ℝ) : Shell U s :=
  WithLp.toLp 2 (fun X => f X.val)

noncomputable def transfer (U : Finset α) (r s : ℕ) : Shell U s →ₗ[ℝ] Shell U r where
  toFun f := WithLp.toLp 2 (fun X => (∑ Y : Layer U s, avoids X.val Y.val * f Y) /
    (U.card-r).choose s)
  map_add' f g := by
    apply PiLp.ext
    intro X
    simp [PiLp.toLp_apply, mul_add, sum_add_distrib, add_div]
  map_smul' c f := by
    apply PiLp.ext
    intro X
    simp [PiLp.toLp_apply, mul_left_comm, ← mul_sum, mul_div_assoc]

theorem transfer_restrict (U : Finset α) (r s : ℕ) (f : Finset α → ℝ) (X : Layer U r) :
    transfer U r s (restrict U s f) X = disjointMean U s f X.val := by
  classical
  have filt : (U.powersetCard s).filter (Disjoint X.val ·) = (U \ X.val).powersetCard s := by
    ext Y
    simp [mem_powersetCard,subset_sdiff,disjoint_comm, and_assoc,and_left_comm,and_comm]
  have hc := mem_powersetCard.mp X.prop
  have hx : (U \ X.val).card = U.card-r := by rw [card_sdiff_of_subset hc.1,hc.2]
  change (∑ Y : Layer U s, avoids X.val Y.val * f Y.val)/_ = _
  rw [sum_coe_sort (U.powersetCard s) (fun Y => avoids X.val Y * f Y)]
  simp only [avoids,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [filt, disjointMean,MMS.Sampling.average,hx]

noncomputable def basisVector (U : Finset α) (s : ℕ) (A : Finset α) : Shell U s :=
  restrict U s (incidence A)

noncomputable def level (U : Finset α) (s d : ℕ) : Submodule ℝ (Shell U s) :=
  Submodule.span ℝ { f | ∃ A ⊆ U, A.card < d ∧ f = basisVector U s A }

theorem basis_mem {U A : Finset α} {s d : ℕ} (hA : A ⊆ U) (h : A.card < d) :
    basisVector U s A ∈ level U s d := Submodule.subset_span ⟨A,hA,h,rfl⟩

theorem level_mono {U : Finset α} {s d e : ℕ} (h : d ≤ e) : level U s d ≤ level U s e :=
  Submodule.span_mono (by rintro f ⟨A,hA,ha,rfl⟩; exact ⟨A,hA,ha.trans_le h,rfl⟩)

theorem level_full (U : Finset α) (s : ℕ) : level U s (s+1) = ⊤ := by
  apply top_unique
  intro f _
  have he (X Y : Layer U s) : incidence X.val Y.val = if X=Y then 1 else 0 := by
    have hx := (mem_powersetCard.mp X.prop).2
    have hy := (mem_powersetCard.mp Y.prop).2
    rw [incidence]
    congr 1
    exact propext ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by omega)),fun h => h ▸ Subset.rfl⟩
  have eq : f = ∑ X : Layer U s, (f X) • basisVector U s X.val := by
    apply PiLp.ext
    intro Y
    let proj := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Layer U s => ℝ) Y
    change f Y = proj (∑ X : Layer U s, (f X) • basisVector U s X.val)
    rw [map_sum]
    change f Y = ∑ X : Layer U s, f X * incidence X.val Y.val
    simp [he,mul_ite]
  rw [eq]
  apply Submodule.sum_mem
  intro X _
  exact Submodule.smul_mem _ _ (basis_mem (mem_powersetCard.mp X.prop).1
    (by rw [(mem_powersetCard.mp X.prop).2]; omega))

noncomputable def signedRate (m s j : ℕ) := inclusionRate m s j * (-1:ℝ)^j

theorem transfer_basis {U A : Finset α} {r s : ℕ} (hA : A ⊆ U) (hrs : r+s ≤ U.card) :
    transfer U r s (basisVector U s A) =
      inclusionRate (U.card-r) s A.card •
        ∑ B ∈ A.powerset, (-1:ℝ)^B.card • basisVector U r B := by
  apply PiLp.ext
  intro X
  rw [basisVector,transfer_restrict,disjointMean_incidence hA X.prop hrs,avoids_eq]
  let proj := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Layer U r => ℝ) X
  change _ = proj (inclusionRate (U.card-r) s A.card •
    ∑ B ∈ A.powerset, (-1:ℝ)^B.card • basisVector U r B)
  rw [map_smul,map_sum]
  rfl

theorem transfer_basis_leading {U A : Finset α} {r s : ℕ} (hA : A ⊆ U) (hrs : r+s ≤ U.card) :
    transfer U r s (basisVector U s A) -
      signedRate (U.card-r) s A.card • basisVector U r A ∈ level U r A.card := by
  classical
  rw [transfer_basis hA hrs, ←sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : A ⊆ A)),
    smul_add, signedRate,mul_smul, add_sub_cancel_right]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro B hB
  obtain ⟨hne,hs⟩ := mem_erase.mp hB
  have hb := mem_powerset.mp hs
  exact Submodule.smul_mem _ _ (basis_mem (hb.trans hA) (card_lt_card (lt_of_le_of_ne hb hne)))

theorem transfer_level {U : Finset α} {r s d : ℕ} (hrs : r+s ≤ U.card) {f : Shell U s}
    (hf : f ∈ level U s d) : transfer U r s f ∈ level U r d := by
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem f hg =>
    obtain ⟨A,hA,hd,rfl⟩ := hg
    rw [transfer_basis hA hrs]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro B hB
    have hs := mem_powerset.mp hB
    exact Submodule.smul_mem _ _ (basis_mem (hs.trans hA) ((card_le_card hs).trans_lt hd))
  | zero => simp
  | add f g _ _ hf hg => simpa using (level U r d).add_mem hf hg
  | smul c f _ hf => simpa using (level U r d).smul_mem c hf

end MMSFormal.Spectral
