import MMSFormal.Part03Sampling.DisjointSamples.Kurtosis

namespace MMSFormal.Spectral
open Finset MMS.Sampling
open scoped RealInnerProductSpace
variable {α : Type*} [DecidableEq α]

/-- Squared masses throughout are taken in the uniform probability measure
on the indicated layer. -/
noncomputable def mass {U : Finset α} {s : ℕ} (f : Shell U s) : ℝ :=
  mean (fun X => f X ^ 2)

theorem mass_eq {U : Finset α} {s : ℕ} (f : Shell U s) :
    mass f = ⟪f,f⟫/(U.card.choose s : ℝ) := by
  simpa only [mass,pow_two] using mean_product f f

theorem transferred_mass {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card)
    (f : Shell U s) : mass (transfer U r s f) = ⟪normal U r s f,f⟫/(U.card.choose s : ℝ) := by
  have h := normalized_adjoint hrs f (transfer U r s f)
  rw [mean_product] at h
  unfold mass
  rw [show (fun X => (transfer U r s f X)^2) = fun X => transfer U r s f X * transfer U r s f X by
    funext; ring]
  calc
    _ = mean (fun Y => normal U r s f Y * f Y) := normalized_adjoint hrs f (transfer U r s f)
    _ = _ := by rw [mean_product, real_inner_comm]

theorem mass_nonneg {U : Finset α} {s : ℕ} (f : Shell U s) : 0 ≤ mass f :=
  mean_nonneg fun _ => sq_nonneg _

noncomputable def linearPart {U : Finset α} {s : ℕ} (e : Shell U s) : Shell U s :=
  (level U s 2).starProjection (centered e)

theorem linear_centered {U : Finset α} {s : ℕ} (hs : s ≤ U.card) (e : Shell U s) :
    linearPart e ∈ (level U s 1)ᗮ := by
  have h := (level U s 1)ᗮ.sub_mem (centered_mem hs e)
    (Submodule.orthogonal_le (level_mono (by decide : 1 ≤ 2))
      ((level U s 2).sub_starProjection_mem_orthogonal (centered e)))
  simpa [linearPart] using h

theorem linear_mass_le {U : Finset α} {s : ℕ} (e : Shell U s) :
    mass (linearPart e) ≤ mass (centered e) := by
  simp only [mass_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((level U s 2).norm_starProjection_apply_le (centered e))

theorem projection_identity {U : Finset α} {s : ℕ} (hs : s ≤ U.card) (e : Shell U s) :
    mean (fun X => e X * linearPart e X) = mass (linearPart e) := by
  let g := linearPart e
  have h := (Submodule.mem_orthogonal _ _).mp
    ((level U s 2).sub_starProjection_mem_orthogonal (centered e)) g
    ((level U s 2).starProjection_apply_mem (centered e))
  change ⟪g,centered e-g⟫=0 at h
  rw [inner_sub_right,sub_eq_zero] at h
  have he : (fun X => e X*g X) = fun X => (centered e X*g X) + mean (fun Y => e Y)*g X := by
    funext X
    change e X*g X = (e X-mean (fun Y => e Y))*g X + _
    ring
  change mean (fun X => e X*g X) = mass g
  rw [he,mean_add,mean_scale,(centered_iff hs g).mp (linear_centered hs e),mul_zero,
    add_zero,mean_product,mass_eq,h]

theorem projection_bound {U : Finset α} {s : ℕ} (e : Shell U s) (B : ℝ)
    (hU : 4 ≤ U.card) (hs : s ≤ U.card) (hB : 1 ≤ B)
    (ev : ∀ i, e i = 0 ∨ e i = 1)
    (h1 : 3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s)
    (h2 : 1-3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s) :
    let b := mean (fun X => e X)
    mass (linearPart e) ≤ b*(b+Real.sqrt ((B-1)*b*(1-b))) := by
  letI := layer_nonempty hs
  have kurt := kurtosis_on_linear (g:=linearPart e) B hU hs
    ((level U s 2).starProjection_apply_mem _) (linear_centered hs e) h1 h2
  exact projection_mass_bound e (linearPart e) B hB ev (projection_identity hs e) kurt

theorem event_variance {U : Finset α} {s : ℕ} (hs : s ≤ U.card) (e : Shell U s)
    (ev : ∀ X, e X=0 ∨ e X=1) : mass (centered e) = mean e*(1-mean e) := by
  letI := layer_nonempty hs
  have eq : (fun X => (e X)^2) = fun X => e X := by
    funext X; rcases ev X with h|h <;> simp [h]
  change mean (fun X => (e X-mean e)^2) = _
  rw [centered_square,eq]
  ring

theorem transfer_variance_le {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card)
    (e : Shell U s) (R S : ℝ)
    (hR : eigenvalue U.card r s 1 ≤ R) (hS : eigenvalue U.card r s 2 ≤ S) :
    mass (transfer U r s (centered e)) ≤ R*mass (linearPart e) +
      S*(mass (centered e)-mass (linearPart e)) := by
  have h := two_level_energy hrs (centered e) (centered_mem (by omega) e)
  dsimp only at h
  calc
    _ ≤ eigenvalue U.card r s 1 * mass (linearPart e) +
        eigenvalue U.card r s 2 * (mass (centered e)-mass (linearPart e)) := by
      rw [transferred_mass hrs,mass_eq,mass_eq]
      simp only [←mul_div_assoc,←sub_div,←add_div]
      exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hR (mass_nonneg _))
      (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr (linear_mass_le e)))

/-- The joint mass is the probability that the first, r-subset event occurs
and that the disjointly chosen s-subset satisfies the second event. -/
noncomputable def joint {U : Finset α} {r s : ℕ} (A : Shell U r) (E : Shell U s) :=
  mean (fun X => A X * transfer U r s E X)

theorem joint_covariance {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card)
    (A : Shell U r) (E : Shell U s) (hA : ∀ X, A X=0 ∨ A X=1)
    (hE : ∀ Y, E Y=0 ∨ E Y=1) (R S : ℝ)
    (hR : eigenvalue U.card r s 1 ≤ R) (hS : eigenvalue U.card r s 2 ≤ S) :
    let a := mean A
    let b := mean E
    let W := mass (linearPart E)
    (joint A E-a*b)^2 ≤ a*(1-a)*(R*W+S*(b*(1-b)-W)) := by
  letI := layer_nonempty (U:=U) (s:=r) (by omega)
  have h := covariance_sq A (fun X => transfer U r s E X)
  rw [←centered_square,←centered_square] at h
  change (joint A E - _ * _)^2 ≤ mass (centered A) * mass (centered (transfer U r s E)) at h
  rw [←transfer_centered hrs,transfer_mean hrs,event_variance (by omega) A hA] at h
  have v := transfer_variance_le hrs E R S hR hS
  rw [event_variance (by omega) E hE] at v
  have p := mass_nonneg (centered A)
  rw [event_variance (by omega) A hA] at p
  exact h.trans (mul_le_mul_of_nonneg_left v p)

end MMSFormal.Spectral
