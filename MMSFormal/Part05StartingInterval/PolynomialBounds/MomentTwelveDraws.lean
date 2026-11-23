import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightDraws
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MMSFormal.MomentTwelve
open Finset MMS.Sampling TwoMark.Archive
open private DrawLaw.μ DrawLaw.μ_zero DrawLaw.expects_product DrawLaw.factor_shape three_mul_drawLength
  from MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightDraws

/-- The same square-weighted residual law is drawn independently four times. -/
noncomputable def expect4 {α : Type*} {s : Finset α} {y H} (L : DrawLaw s y H) :
    ((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L.expect fun a b => L.expect fun c d => f ![a,b,c,d]
  map_add' f g := by
    change L.expect (fun a b => L.expect
      ((fun c d => f ![a,b,c,d]) + (fun c d => g ![a,b,c,d]))) = _
    simp_rw [map_add]
    exact map_add L.expect _ _
  map_smul' α f := by
    change L.expect (fun a b => L.expect (α • (fun c d => f ![a,b,c,d]))) = _
    simp_rw [map_smul]
    exact map_smul L.expect _ _

variable {α : Type*} {s : Finset α} {y : α → ℝ} {H : ℝ}

theorem le_expect4 (L : DrawLaw s y H) (f : (Fin 4 → ℝ) → ℝ) (lo hi target : ℝ)
    (support : ∀ i ∈ s, lo ≤ y i ∧ y i ≤ hi)
    (bound : ∀ z, (∀ i, lo ≤ z i ∧ z i ≤ hi) → target ≤ f z) : target ≤ expect4 L f := by
  change target ≤ L.expect (fun a b => L.expect fun c d => f ![a,b,c,d])
  apply L.le_expect
  intro a ha b hb
  apply L.le_expect
  intro c hc d hd
  apply bound
  intro i
  fin_cases i <;> first | exact support a ha | exact support b hb | exact support c hc | exact support d hd

private theorem product_expect (L : DrawLaw s y H) (v : Fin 4 → ℕ) :
    expect4 L (fun z => ∏ i, z i^v i) = ∏ i, DrawLaw.μ L (v i) := by
  change L.expect (fun a b => L.expect (fun c d => ∏ i : Fin 4, (![a,b,c,d] i : ℝ)^v i)) = _
  have eq (a b : ℝ) :
      (fun c d : ℝ => ∏ i : Fin 4, (![a,b,c,d] i : ℝ)^v i) =
        (a^v 0*b^v 1) • (fun c d : ℝ => c^v 2*d^v 3) := by
    funext c d
    simp [Fin.prod_univ_four, mul_assoc]
  simp_rw [eq,map_smul,smul_eq_mul,DrawLaw.expects_product L]
  have eq' : (fun a b : ℝ => a^v 0*b^v 1*(DrawLaw.μ L (v 2)*DrawLaw.μ L (v 3))) =
      (DrawLaw.μ L (v 2)*DrawLaw.μ L (v 3)) • (fun a b : ℝ => a^v 0*b^v 1) := by funext a b; exact mul_comm _ _
  rw [eq',map_smul,smul_eq_mul,DrawLaw.expects_product L,Fin.prod_univ_four]
  ring

/-- Symmetrization over the four draw positions, including the multiplicities
of repeated exponents. This is the average used in the archived certificates. -/
noncomputable def symPower4 (v : Fin 4 → ℕ) : (Fin 4 → ℝ) → ℝ :=
  (1/24:ℝ) • ∑ σ : Equiv.Perm (Fin 4), (fun z : Fin 4 → ℝ => ∏ i, z i ^ v (σ i))

noncomputable def drawKernel (as : List ℕ) (H : ℝ) : (Fin 4 → ℝ) → ℝ :=
  H^as.length • symPower4 (fun i => (drawPowers as).getD i 0)

private theorem sym_expect (L : DrawLaw s y H) (v : Fin 4 → ℕ) :
    expect4 L (symPower4 v) = ∏ i, DrawLaw.μ L (v i) := by
  rw [symPower4,map_smul,map_sum]
  simp_rw [product_expect]
  have inv (σ : Equiv.Perm (Fin 4)) : (∏ i, DrawLaw.μ L (v (σ i))) = ∏ i, DrawLaw.μ L (v i) :=
    Equiv.prod_comp σ fun i => DrawLaw.μ L (v i)
  simp_rw [inv]
  simp [Fintype.card_perm, Nat.factorial]

theorem kernel_shape (L : DrawLaw s y H) (as : List ℕ) (ha : ∀ a ∈ as, 2 ≤ a)
    (hd : as.sum ≤ 12) :
    expect4 L (drawKernel as H) = (as.map (powerSum y s)).prod := by
  rw [drawKernel,map_smul,sym_expect,DrawLaw.factor_shape L as ha,smul_eq_mul]
  congr 1
  have n : (drawPowers as).length ≤ 4 := by have := three_mul_drawLength as; omega
  generalize drawPowers as = ls at n ⊢
  rw [Fin.prod_univ_four]
  rcases ls with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,es⟩⟩⟩⟩⟩ <;>
    simp_all [DrawLaw.μ_zero L,List.getD,mul_assoc]

end MMSFormal.MomentTwelve
