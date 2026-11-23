import MMSFormal.Part03Sampling.DisjointSamples.Normal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace MMSFormal.Spectral
open Finset
open scoped RealInnerProductSpace
variable {α : Type*} [DecidableEq α]

private theorem orthogonal_zero {U : Finset α} {s d : ℕ} {f : Shell U s}
    (hf : f ∈ level U s d) (ho : f ∈ (level U s d)ᗮ) : f = 0 :=
  inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho f hf)

private theorem normal_split {U : Finset α} {r s d : ℕ} (hrs : r+s ≤ U.card)
    {g z : Shell U s} (hg : g ∈ level U s d) (hz : z ∈ (level U s d)ᗮ) :
    ⟪normal U r s (g+z),g+z⟫ = ⟪normal U r s g,g⟫ + ⟪normal U r s z,z⟫ := by
  have cross := (Submodule.mem_orthogonal _ _).mp hz _ (normal_level hrs hg)
  have other : ⟪normal U r s z,g⟫ = 0 := by
    rw [normal_symmetric U hrs z g,real_inner_comm]
    exact cross
  simp [inner_add_left,inner_add_right,cross,other]

private theorem mass_split {U : Finset α} {s d : ℕ}
    {g z : Shell U s} (hg : g ∈ level U s d) (hz : z ∈ (level U s d)ᗮ) :
    ⟪g+z,g+z⟫ = ⟪g,g⟫ + ⟪z,z⟫ := by
  have h1 := (Submodule.mem_orthogonal _ _).mp hz g hg
  have h2 := (Submodule.mem_orthogonal' _ _).mp hz g hg
  simp [inner_add_left,inner_add_right,h1,h2]

theorem decay_level {U : Finset α} {r s m : ℕ} (hrs : r+s ≤ U.card)
    (d : ℕ) {f : Shell U s} (hf : f ∈ level U s d) (ho : f ∈ (level U s m)ᗮ) :
    ⟪normal U r s f,f⟫ ≤ eigenvalue U.card r s m * ⟪f,f⟫ := by
  induction d generalizing f with
  | zero =>
    have h := orthogonal_zero (level_mono (Nat.zero_le m) hf) ho
    simp [h]
  | succ d ih =>
    by_cases hdm : d < m
    · have h := orthogonal_zero (level_mono (by omega) hf) ho
      simp [h]
    have hmd : m ≤ d := by omega
    let g := (level U s d).starProjection f
    let z := f-g
    have hg : g ∈ level U s d := (level U s d).starProjection_apply_mem f
    have hz : z ∈ (level U s d)ᗮ := (level U s d).sub_starProjection_mem_orthogonal f
    have hz' : z ∈ level U s (d+1) := (level U s (d+1)).sub_mem hf (level_mono (by omega) hg)
    have he := eigen_on_layer hrs hz' hz
    have hgo : g ∈ (level U s m)ᗮ := by
      have h := (level U s m)ᗮ.sub_mem ho (Submodule.orthogonal_le (level_mono hmd) hz)
      simpa [z] using h
    have low := ih hg hgo
    have high := mul_le_mul_of_nonneg_right (eigenvalue_antitone hrs hmd) (real_inner_self_nonneg (x:=z))
    have hsum : g+z = f := by simp [z]
    rw [←hsum, normal_split hrs hg hz, mass_split hg hz, he,real_inner_smul_left,mul_add]
    exact add_le_add low high

/-- Every centered statistic splits into its linear projection and its
orthogonal residual. Their squared masses are damped separately by R₁ and R₂. -/
theorem two_level_energy {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card)
    (f : Shell U s) (hc : f ∈ (level U s 1)ᗮ) :
    let g := (level U s 2).starProjection f
    ⟪normal U r s f,f⟫ ≤ eigenvalue U.card r s 1 * ⟪g,g⟫ +
      eigenvalue U.card r s 2 * (⟪f,f⟫-⟪g,g⟫) := by
  dsimp only
  let g := (level U s 2).starProjection f
  let z := f-g
  have hg : g ∈ level U s 2 := (level U s 2).starProjection_apply_mem f
  have hz : z ∈ (level U s 2)ᗮ := (level U s 2).sub_starProjection_mem_orthogonal f
  have hgo : g ∈ (level U s 1)ᗮ := by
    have h := (level U s 1)ᗮ.sub_mem hc (Submodule.orthogonal_le (level_mono (by decide : 1 ≤ 2)) hz)
    simpa [z] using h
  have he := eigen_on_layer (j:=1) hrs hg hgo
  have high := decay_level hrs (s+1) (f:=z) (by rw [level_full]; trivial) hz
  have hsum : g+z = f := by simp [z]
  change _ ≤ _ * ⟪g,g⟫ + _ * (_-⟪g,g⟫)
  rw [←hsum,normal_split hrs hg hz, mass_split hg hz,he,real_inner_smul_left,add_sub_cancel_left]
  exact add_le_add_left high _

end MMSFormal.Spectral
