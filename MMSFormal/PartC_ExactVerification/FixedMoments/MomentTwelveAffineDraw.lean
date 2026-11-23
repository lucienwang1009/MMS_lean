import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHead
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MMSFormal.MomentTwelve.Fixed
open Finset

private def axisCoefficient (lo hi : ℚ) (a j : ℕ) : ℚ :=
  a.choose j * lo^(a-j) * (hi-lo)^j

private theorem axis_value (lo hi : ℚ) (a : ℕ) (y : ℝ) :
    ∑ j ∈ range (a+1), (axisCoefficient lo hi a j:ℝ)*y^j =
      ((lo:ℝ)+((hi:ℝ)-lo)*y)^a := by
  rw [add_comm (lo:ℝ),add_pow]
  apply sum_congr rfl
  intro j _
  simp only [axisCoefficient,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_sub,mul_pow]
  ring

/-- Independent binomial expansions of the four translated draw powers. The
result no longer depends on the support endpoints when used with a unit cube. -/
def translateGroup (lo hi : ℚ) (g : List ℕ) : Weighted (List ℕ) :=
  let α (i : ℕ) := g.getD i 0
  let β (i j : ℕ) := axisCoefficient lo hi (α i) j
  (List.range (α 0+1)).flatMap fun a => (List.range (α 1+1)).flatMap fun b =>
    (List.range (α 2+1)).flatMap fun c => (List.range (α 3+1)).map fun d =>
      ([a,b,c,d], β 0 a * β 1 b * β 2 c * β 3 d)

private theorem flat_sum {β γ : Type*} (xs : List β) (f : β → List γ) (G : γ → ℝ) :
    ((xs.flatMap f).map G).sum = (xs.map fun a => ((f a).map G).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem sum_rangeList (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

private theorem perm_power (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ) (v : Fin 4 → ℕ) :
    (∏ i, t i ^ v (σ i)) = ∏ i, t (σ.symm i)^v i := by
  simpa using (Equiv.prod_comp σ (fun i => t (σ.symm i)^v i))

private theorem unsym_translate (lo hi : ℚ) (g : List ℕ) (t : Fin 4 → ℝ) :
    weightedValue (translateGroup lo hi g) (fun h => ∏ i, t i ^ h.getD i.val 0) =
      ∏ i, ((lo:ℝ)+((hi:ℝ)-lo)*(t i)) ^ g.getD i.val 0 := by
  simp only [translateGroup,weightedValue,flat_sum,List.map_map,Function.comp_def,
    sum_rangeList,Fin.prod_univ_four,Rat.cast_mul]
  simp only [Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,List.getD_cons_zero,List.getD_cons_succ]
  let B (i : Fin 4) (j : ℕ) := (axisCoefficient lo hi (g.getD i.val 0) j:ℝ) * t i^j
  have product (a b c d : ℕ) :
      (axisCoefficient lo hi (g.getD 0 0) a:ℝ) *
      (axisCoefficient lo hi (g.getD 1 0) b:ℝ) *
      (axisCoefficient lo hi (g.getD 2 0) c:ℝ) *
      (axisCoefficient lo hi (g.getD 3 0) d:ℝ) *
      (t 0 ^ a * t 1 ^ b * t 2 ^ c * t 3 ^ d) = B 0 a * (B 1 b * (B 2 c * B 3 d)) := by
    change _ = ((axisCoefficient lo hi (g.getD 0 0) a:ℝ) * t 0^a) * _
    norm_num [B] <;> ring
  simp_rw [product, ←mul_sum]
  simp_rw [←sum_mul]
  simp only [B,Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,axis_value]
  ring

private theorem weighted_sum {α β : Type} [Fintype β] (es : Weighted α) (f : β → α → ℝ) :
    weightedValue es (fun e => (1/24:ℝ) * ∑ i, f i e) =
      (1/24:ℝ) * ∑ i, weightedValue es (f i) := by
  induction es with
  | nil => simp [weightedValue]
  | cons a es ih =>
    change (a.2:ℝ)*((1/24:ℝ)*∑ i, f i a.1) + weightedValue es (fun e => (1/24:ℝ)*∑ i, f i e) = _
    rw [ih]
    simp only [weightedValue,List.map_cons,List.sum_cons,sum_add_distrib,←mul_sum]
    ring

theorem translate_value (lo hi : ℚ) (g : List ℕ) (t : Fin 4 → ℝ) :
    weightedValue (translateGroup lo hi g) (sym t) =
      sym (fun i => (lo:ℝ)+((hi:ℝ)-lo)*t i) g := by
  let f (σ : Equiv.Perm (Fin 4)) (h : List ℕ) := ∏ i : Fin 4, t i ^ h.getD (σ i).val 0
  have e : sym t = fun h => (1/24:ℝ)*∑ σ, f σ h := by
    funext h
    simp only [sym,symPower4,f,Pi.smul_apply,sum_apply,smul_eq_mul]
  rw [e,weighted_sum]
  simp only [sym,symPower4,Pi.smul_apply,sum_apply,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro σ _
  have eq (h : List ℕ) : f σ h = ∏ i : Fin 4, t (σ.symm i)^h.getD i.val 0 :=
    perm_power σ t (fun i => h.getD i.val 0)
  simp_rw [show f σ = fun h : List ℕ => ∏ i : Fin 4, t (σ.symm i)^h.getD i.val 0 from funext eq]
  rw [unsym_translate,perm_power σ (fun i => (lo:ℝ)+((hi:ℝ)-lo)*t i) (fun i => g.getD i.val 0)]

end MMSFormal.MomentTwelve.Fixed
