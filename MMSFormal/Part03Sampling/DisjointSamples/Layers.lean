import MMSFormal.Part03Sampling.DisjointSamples.Moments

namespace MMSFormal.Spectral
open Finset
open scoped RealInnerProductSpace
variable {α : Type*} [DecidableEq α]

theorem layer_card (U : Finset α) (s : ℕ) : Fintype.card (Layer U s) = U.card.choose s := by
  simp [Layer]

theorem layer_nonempty {U : Finset α} {s : ℕ} (h : s ≤ U.card) : Nonempty (Layer U s) :=
  Fintype.card_pos_iff.mp ((layer_card U s).symm ▸ Nat.choose_pos h)

theorem mean_restrict (U : Finset α) (s : ℕ) (f : Finset α → ℝ) :
    mean (fun X : Layer U s => f X.val) = MMS.Sampling.average U s f := by
  rw [mean,layer_card,sum_coe_sort,MMS.Sampling.average]

theorem mean_product {U : Finset α} {s : ℕ} (f g : Shell U s) :
    mean (fun X => f X*g X) = ⟪g,f⟫/(U.card.choose s : ℝ) := by
  rw [mean,layer_card,PiLp.inner_apply]
  rfl

private theorem edges (v r s : ℕ) (hrs : r+s ≤ v) :
    v.choose r * (v-r).choose s = v.choose s * (v-s).choose r := by
  have h1 := Nat.choose_mul hrs (show r ≤ r+s by omega)
  have h2 := Nat.choose_mul hrs (show s ≤ r+s by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [←h1,←h2,Nat.choose_symm_of_eq_add (n:=r+s) (a:=r) (b:=s) rfl]

theorem normalized_adjoint {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card)
    (f : Shell U s) (g : Shell U r) :
    mean (fun X => g X*(transfer U r s f) X) =
      mean (fun Y => (transfer U s r g) Y*f Y) := by
  rw [mean_product,mean_product]
  have h := transfer_pairing U hrs f g
  have hp : 0 < (U.card.choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hp' : 0 < (U.card.choose s:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hq : 0 < ((U.card-r).choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have he : (U.card.choose r : ℝ)*(U.card-r).choose s =
      (U.card.choose s : ℝ)*(U.card-s).choose r := by exact_mod_cast edges U.card r s hrs
  apply (div_eq_div_iff hp.ne' hp'.ne').mpr
  apply mul_right_cancel₀ hq.ne'
  linear_combination (U.card.choose s:ℝ)*h - ⟪f,transfer U s r g⟫*he

noncomputable def constant (U : Finset α) (s : ℕ) (c : ℝ) : Shell U s :=
  WithLp.toLp 2 (fun _ => c)

theorem transfer_constant {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card) (c : ℝ) :
    transfer U r s (constant U s c) = constant U r c := by
  apply PiLp.ext
  intro X
  change transfer U r s (restrict U s (fun _ => c)) X = c
  rw [transfer_restrict,disjointMean,MMS.Sampling.average_const]
  have h := mem_powersetCard.mp X.prop
  rw [card_sdiff_of_subset h.1,h.2]
  omega

theorem transfer_mean {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card) (f : Shell U s) :
    mean (fun X => transfer U r s f X) = mean (fun Y => f Y) := by
  have h := normalized_adjoint hrs f (constant U r 1)
  rw [transfer_constant (by omega)] at h
  simpa [constant] using h

theorem centered_iff {U : Finset α} {s : ℕ} (hs : s ≤ U.card) (f : Shell U s) :
    f ∈ (level U s 1)ᗮ ↔ mean (fun X => f X) = 0 := by
  have hn : (U.card.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  have one : basisVector U s ∅ = constant U s 1 := by
    apply PiLp.ext; intro X; simp [basisVector,restrict,incidence,constant]
  have pair := mean_product f (constant U s 1)
  simp [constant] at pair
  change mean (fun X => f X) = ⟪constant U s 1,f⟫ / _ at pair
  constructor
  · intro h
    have c := (Submodule.mem_orthogonal _ _).mp h _ (basis_mem (s:=s) (empty_subset U) (by simp : (∅:Finset α).card < 1))
    rw [one] at c
    change mean (fun X => f X) = _
    simpa [c] using pair
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    change w ∈ Submodule.span ℝ _ at hw
    induction hw using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨A,hA,hd,rfl⟩ := hg
      have he : A = ∅ := card_eq_zero.mp (by omega)
      rw [he,one]
      exact (div_eq_zero_iff.mp (h ▸ pair.symm)).resolve_right hn
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
    | smul c x _ hx => simp [real_inner_smul_left,hx]

noncomputable def centered {U : Finset α} {s : ℕ} (f : Shell U s) : Shell U s :=
  f - constant U s (mean (fun X => f X))

theorem centered_mem {U : Finset α} {s : ℕ} (hs : s ≤ U.card) (f : Shell U s) :
    centered f ∈ (level U s 1)ᗮ := by
  letI := layer_nonempty hs
  apply (centered_iff hs _).mpr
  change mean (fun X => f X-mean (fun Y => f Y)) = 0
  rw [mean_sub,mean_const,sub_self]

theorem transfer_centered {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card) (f : Shell U s) :
    transfer U r s (centered f) = centered (transfer U r s f) := by
  rw [centered,map_sub,transfer_constant hrs,centered,transfer_mean hrs]

end MMSFormal.Spectral
