import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveVerified
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveDraws
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightShift
import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation

namespace MMSFormal.MomentTwelve
open Finset MMS.Sampling MMS37.Population TwoMark.Archive
open OneMark (ResidualFrame mean energy)

/-- Pointwise score of a shifted sample polynomial on four residual coordinates. -/
noncomputable def polyKernel (m s : ℕ) (cs : List ℤ) (d H : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  ∑ l ∈ range cs.length, shiftCoeff cs d l *
    ((shapeTerms m s l).map (fun e => (e.2:ℝ)*drawKernel e.1 H z)).sum

variable {α : Type*} [DecidableEq α] {S : Finset α} {y : α → ℝ} {H : ℝ}

/-- Integrating the symmetric four-draw kernel of a polynomial gives its exact
expectation under uniform sampling without replacement from the centered residual. -/
theorem expect_polyKernel (L : DrawLaw S y H) (s : ℕ) (cs : List ℤ) (d : ℝ)
    (hcard : 12 ≤ S.card) (hs : s ≤ S.card) (degree : cs.length ≤ 13)
    (centered : ∑ i ∈ S, y i = 0) :
    expect4 L (polyKernel S.card s cs d H) =
      average S s (fun T => value cs (d + ∑ i ∈ T, y i)) := by
  let term (e : List ℕ × ℚ) := (e.2:ℝ) • drawKernel e.1 H
  let kernel (l : ℕ) := ((shapeTerms S.card s l).map term).sum
  have eval_terms (terms : List (List ℕ × ℚ)) (z : Fin 4 → ℝ) :
      (terms.map term).sum z = (terms.map (fun e => (e.2:ℝ) * drawKernel e.1 H z)).sum := by
    induction terms with
    | nil => rfl
    | cons e es ih => simpa only [List.map_cons,List.sum_cons,Pi.add_apply,term,Pi.smul_apply,
        smul_eq_mul] using congrArg ((e.2:ℝ) * drawKernel e.1 H z + ·) ih
  have expand : polyKernel S.card s cs d H = ∑ l ∈ range cs.length, shiftCoeff cs d l • kernel l := by
    funext z
    simp only [polyKernel,sum_apply,Pi.smul_apply,smul_eq_mul,kernel,eval_terms]
  rw [expand,map_sum,average_shift S s (fun T => ∑ i ∈ T, y i)]
  apply sum_congr rfl
  intro l hl
  have h12 : l ≤ 12 := by have := mem_range.mp hl; omega
  rw [map_smul,smul_eq_mul,sampleMoment S y s l h12 hcard hs centered]
  congr 1
  simp only [kernel,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨ha,es⟩ := shape_valid h12 he
  change expect4 L ((e.2:ℝ) • drawKernel e.1 H) = _
  rw [map_smul,smul_eq_mul,kernel_shape L _ ha (es.le.trans h12)]

/-- A global indicator minorant bounds a physical branch probability, including
a zero sample sum and a residual of zero energy. -/
theorem expect_polyKernel_le_branch (L : DrawLaw S y H) (s : ℕ) (cs : List ℤ) (d scale : ℝ)
    (hcard : 12 ≤ S.card) (hs : s ≤ S.card) (degree : cs.length ≤ 13)
    (centered : ∑ i ∈ S, y i = 0)
    (minorant : ∀ x, value cs x ≤ scale * (if 0 ≤ x then 1 else 0)) :
    expect4 L (polyKernel S.card s cs d H) ≤ scale * branchProb S s y d := by
  rw [expect_polyKernel L s cs d hcard hs degree centered,branchProb_eq_average,←average_mul]
  exact average_mono (fun T _ => minorant (d + ∑ i ∈ T, y i))


/-- A one-mark certificate transfers a four-draw score bound to the actual win
probability. The same centered residual is used for the omitted and selected
branches, with sample sizes k and k-1 respectively. -/
theorem frame_bound {α : Type*} [DecidableEq α] {n k : ℕ} {mark F : ℝ}
    (f : ResidualFrame α n k mark F) (polys : Bool → List ℤ)
    {scale target lo hi : ℝ} (scale_pos : 0 < scale) (hn : 13 ≤ n) (hk : k < n)
    (degree : ∀ b, (polys b).length ≤ 13)
    (minorant : ∀ b x, value (polys b) x ≤ scale * (if 0 ≤ x then 1 else 0))
    (support : ∀ i ∈ f.s, lo ≤ f.y i ∧ f.y i ≤ hi)
    (score : ∀ z, (∀ i, lo ≤ z i ∧ z i ≤ hi) →
      target * scale ≤
        (1-(k:ℝ)/n) * polyKernel (n-1) k (polys false) (mean n k mark false) (energy n k mark) z +
        ((k:ℝ)/n) * polyKernel (n-1) (k-1) (polys true) (mean n k mark true) (energy n k mark) z) :
    target ≤ F := by
  have card_eq := f.card_eq
  have hcard : 12 ≤ f.s.card := by omega
  let L := drawLaw f.s f.y (card_pos.mp (by omega)) f.norm_eq
  let p := (k:ℝ)/n
  let K := fun (b : Bool) => polyKernel (n-1) (if b then k-1 else k) (polys b)
    (mean n k mark b) (energy n k mark)
  have bound (b : Bool) :
      expect4 L (K b) ≤ scale * branchProb f.s (if b then k-1 else k) f.y (mean n k mark b) := by
    have hsize : (if b then k-1 else k) ≤ f.s.card := by cases b <;> simp <;> omega
    have h := expect_polyKernel_le_branch L _ (polys b) (mean n k mark b) scale hcard hsize
      (degree b) f.centered (minorant b)
    rwa [card_eq] at h
  have low : target * scale ≤ expect4 L ((1-p) • K false + p • K true) :=
    le_expect4 L _ lo hi _ support score
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at low
  have np : 0 ≤ p := by dsimp [p]; positivity
  have nq : 0 ≤ 1-p := by
    apply sub_nonneg.mpr
    exact (div_le_one (by exact_mod_cast (show 0 < n by omega))).2 (by exact_mod_cast hk.le)
  have ub := add_le_add (mul_le_mul_of_nonneg_left (bound false) nq)
    (mul_le_mul_of_nonneg_left (bound true) np)
  apply (mul_le_mul_iff_of_pos_right scale_pos).mp
  calc
    target * scale ≤ _ := low.trans ub
    _ = ((1-p) * branchProb f.s k f.y (mean n k mark false) +
        p * branchProb f.s (k-1) f.y (mean n k mark true)) * scale := by dsimp; ring
    _ = F * scale := congrArg (· * scale) f.success_eq.symm


/-- A zero-mark row applies directly to the full centered population, or to a
centered complement with its own sample size and target. -/
theorem zero_bound (S : Finset α) (y : α → ℝ) {s : ℕ} {H lo hi scale target : ℝ}
    (cs : List ℤ) (hscale : 0 < scale) (hcard : 12 ≤ S.card) (hs : s ≤ S.card)
    (h0 : ∑ i ∈ S, y i = 0) (henergy : powerSum y S 2 = H)
    (degree : cs.length ≤ 13) (minorant : ∀ x, value cs x ≤ scale * (if 0 ≤ x then 1 else 0))
    (support : ∀ i ∈ S, lo ≤ y i ∧ y i ≤ hi)
    (score : ∀ z, (∀ i, lo ≤ z i ∧ z i ≤ hi) → target * scale ≤ polyKernel S.card s cs 0 H z) :
    target ≤ success S s y := by
  let L := drawLaw S y (card_pos.mp (by omega)) henergy
  have lower := le_expect4 L _ lo hi _ support score
  have upper := expect_polyKernel_le_branch L s cs 0 scale hcard hs degree h0 minorant
  rw [success_eq_branchProb]
  exact (mul_le_mul_iff_of_pos_right hscale).mp ((lower.trans upper).trans_eq (mul_comm _ _))

end MMSFormal.MomentTwelve
