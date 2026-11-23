import MMSFormal.Part03Sampling.DisjointSamples.Incidence

namespace MMSFormal.Spectral
open Finset
open scoped RealInnerProductSpace
variable {α : Type*} [DecidableEq α]

noncomputable def normal (U : Finset α) (r s : ℕ) : Shell U s →ₗ[ℝ] Shell U s :=
  (transfer U s r).comp (transfer U r s)

noncomputable def eigenvalue (v r s j : ℕ) : ℝ :=
  inclusionRate (v-r) s j * inclusionRate (v-s) r j

theorem eigenvalue_nonneg (v r s j : ℕ) : 0 ≤ eigenvalue v r s j := by
  unfold eigenvalue inclusionRate
  positivity

private theorem rate_nonneg (m s j : ℕ) : 0 ≤ inclusionRate m s j := by
  unfold inclusionRate
  positivity

private theorem rate_antitone (m s : ℕ) (hs : s ≤ m) : Antitone (inclusionRate m s) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases h : j < s
  · have j₁ : 0 < (m.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have j₀ : 0 < (m.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    unfold inclusionRate
    apply (div_le_div_iff₀ j₁ j₀).mpr
    exact_mod_cast (show s.choose (j+1) * m.choose j ≤ s.choose j * m.choose (j+1) by
      apply Nat.le_of_mul_le_mul_right (c := j+1) _ (by omega)
      calc
        _ = (s.choose (j+1) * (j+1)) * m.choose j := by ac_rfl
        _ = (s.choose j * (s-j)) * m.choose j := by rw [Nat.choose_succ_right_eq]
        _ ≤ (s.choose j * (m-j)) * m.choose j := by gcongr
        _ = s.choose j * (m.choose j * (m-j)) := by ac_rfl
        _ = _ := by rw [← Nat.choose_succ_right_eq m j]; ac_rfl)
  · unfold inclusionRate
    rw [Nat.choose_eq_zero_of_lt (show s < j+1 by omega),Nat.cast_zero,zero_div]
    positivity

theorem eigenvalue_antitone {v r s : ℕ} (hrs : r+s ≤ v) : Antitone (eigenvalue v r s) := by
  intro i j h
  exact mul_le_mul (rate_antitone _ _ (by omega : s ≤ v-r) h)
    (rate_antitone _ _ (by omega : r ≤ v-s) h) (rate_nonneg ..) (rate_nonneg ..)

theorem normal_level {U : Finset α} {r s d : ℕ} (hrs : r+s ≤ U.card) {f : Shell U s}
    (hf : f ∈ level U s d) : normal U r s f ∈ level U s d :=
  transfer_level (by omega) (transfer_level hrs hf)

theorem normal_leading {U : Finset α} {r s j : ℕ} (hrs : r+s ≤ U.card) {f : Shell U s}
    (hf : f ∈ level U s (j+1)) :
    normal U r s f - eigenvalue U.card r s j • f ∈ level U s j := by
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem x hg =>
    obtain ⟨A,hA,hd,rfl⟩ := hg
    rcases Nat.lt_or_ge A.card j with lt | ge
    · have h : basisVector U s A ∈ level U s j := basis_mem hA lt
      exact (level U s j).sub_mem (normal_level hrs h) ((level U s j).smul_mem _ h)
    have eq : A.card = j := by omega
    subst j
    have h1 := transfer_level (r:=s) (s:=r) (by omega)
      (transfer_basis_leading hA hrs)
    have h2 := (level U s A.card).smul_mem (signedRate (U.card-r) s A.card)
      (transfer_basis_leading (r:=s) (s:=r) hA (by omega))
    rw [map_sub,map_smul] at h1
    rw [smul_sub,smul_smul] at h2
    have total := (level U s A.card).add_mem h1 h2
    rw [sub_add_sub_cancel] at total
    have eqRate : signedRate (U.card-r) s A.card * signedRate (U.card-s) r A.card =
        eigenvalue U.card r s A.card := by
      unfold signedRate eigenvalue
      calc
        _ = inclusionRate (U.card-r) s A.card * inclusionRate (U.card-s) r A.card *
            (((-1:ℝ)*(-1))^A.card) := by rw [mul_pow]; ring
        _ = _ := by simp
    rw [eqRate] at total
    exact total
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact (level U s j).add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul,smul_comm (eigenvalue _ _ _ _) c,←smul_sub]
    exact (level U s j).smul_mem c hx

/-- Double counting the two ends of every disjoint ordered pair. The two
denominators allow the input and output layers to have different sizes. -/
theorem transfer_pairing (U : Finset α) {r s : ℕ} (hrs : r+s ≤ U.card)
    (f : Shell U s) (g : Shell U r) :
    ⟪transfer U r s f,g⟫ * ((U.card-r).choose s : ℝ) =
      ⟪f,transfer U s r g⟫ * ((U.card-s).choose r : ℝ) := by
  have d₁ : (0:ℝ) < (U.card-r).choose s := by exact_mod_cast Nat.choose_pos (by omega)
  have d₂ : (0:ℝ) < (U.card-s).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [PiLp.inner_apply]
  change (∑ X : Layer U r, g X * ((∑ Y : Layer U s, avoids X.val Y.val * f Y)/_))*_ =
    (∑ Y : Layer U s, ((∑ X : Layer U r, avoids Y.val X.val * g X)/_) * f Y)*_
  rw [sum_mul,sum_mul]
  have rsum (X : Layer U r) :
      g X * ((∑ Y : Layer U s, avoids X.val Y.val * f Y) / (U.card-r).choose s) *
        (U.card-r).choose s = ∑ Y : Layer U s, avoids X.val Y.val * f Y * g X := by
    rw [←sum_mul]
    field_simp
  have ssum (Y : Layer U s) :
      ((∑ X : Layer U r, avoids Y.val X.val * g X) / (U.card-s).choose r) * f Y *
        (U.card-s).choose r = ∑ X : Layer U r, avoids X.val Y.val * f Y * g X := by
    simp_rw [mul_right_comm (avoids _ _) (f Y)]
    rw [←sum_mul]
    simp_rw [show ∀ X : Layer U r, avoids X.val Y.val = avoids Y.val X.val by
      intro X; simp [avoids,disjoint_comm]]
    field_simp
  simp_rw [rsum,ssum]
  rw [sum_comm]

theorem normal_symmetric (U : Finset α) {r s : ℕ} (hrs : r+s ≤ U.card) :
    (normal U r s).IsSymmetric := by
  intro f g
  have d : ((U.card-s).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  apply mul_right_cancel₀ d
  have h := transfer_pairing U (r:=s) (s:=r) (by omega) (transfer U r s f) g
  have h' := transfer_pairing U (r:=s) (s:=r) (by omega) (transfer U r s g) f
  rw [←real_inner_comm (transfer U r s g) (transfer U r s f)] at h'
  rw [←real_inner_comm (transfer U s r (transfer U r s g)) f] at h'
  exact h.trans h'.symm

theorem eigen_on_layer {U : Finset α} {r s j : ℕ} (hrs : r+s ≤ U.card)
    {f : Shell U s} (hf : f ∈ level U s (j+1)) (ho : f ∈ (level U s j)ᗮ) :
    normal U r s f = eigenvalue U.card r s j • f := by
  let D := normal U r s f - eigenvalue U.card r s j • f
  have hD : D ∈ level U s j := normal_leading hrs hf
  have hInner := (Submodule.mem_orthogonal' _ _).mp ho
  have h : ⟪D,D⟫ = 0 := by
    change ⟪normal U r s f - eigenvalue U.card r s j • f,D⟫ = 0
    rw [inner_sub_left,real_inner_smul_left,normal_symmetric U hrs f D,
      hInner _ (normal_level hrs hD),hInner _ hD]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

end MMSFormal.Spectral
