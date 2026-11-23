import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHead
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

namespace MMSFormal.MomentTwelve.Fixed
open Finset Archive Certificates.SignPolynomial Certificates.LowerFour
open TwoMark.Archive (exprSum exprSum_val monomial monomial_val)
open OneMark.Continuous (scaledWeight)
open private scaledWeight_cast chartAxisVal from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

abbrev orderings := permsOfList (List.finRange 4)

def symExpr (lo hi : Fin 4 → ℚ) (g : List ℕ) : Expr :=
  let x (i : Fin 4) (σ : Equiv.Perm (Fin 4)) := monomial (TwoMark.axis (lo i) (hi i) i) (g.getD (σ i) 0)
  rational (1/24) * exprSum (fun σ => x 0 σ*x 1 σ*x 2 σ*x 3 σ) orderings

private theorem order_sum (f : Equiv.Perm (Fin 4) → ℝ) :
    (orderings.map f).sum = ∑ σ, f σ := by
  have nodup : orderings.Nodup := nodup_permsOfList (List.nodup_finRange _)
  have all : orderings.toFinset = univ := by
    ext σ
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact mem_permsOfList_of_mem fun i _ => List.mem_finRange i
  rw [←List.sum_toFinset f nodup,all]

theorem symExpr_val (lo hi : Fin 4 → ℚ) (g : List ℕ) (x y z w : ℝ) :
    (symExpr lo hi g).val x y z w =
      sym (fun i => (lo i:ℝ) + ![x,y,z,w] i * ((hi i:ℝ)-lo i)) g := by
  simp only [symExpr,sym,symPower4,exprSum_val,Pi.smul_apply,sum_apply,smul_eq_mul,
    Fin.prod_univ_four,show ∀ (a b : Expr), (a*b).val x y z w = a.val x y z w*b.val x y z w by intros; rfl,
    rational_val,monomial_val,chartAxisVal,order_sum]
  norm_num

def commonDen : Weighted (List ℕ) → ℕ
  | [] => 1
  | e::es => e.2.den.lcm (commonDen es)

private theorem den_pos (es : Weighted (List ℕ)) : 0 < commonDen es := by
  induction es with
  | nil => decide
  | cons e es ih => exact Nat.lcm_pos e.2.den_pos ih

private theorem den_mem {es : Weighted (List ℕ)} {e} (he : e ∈ es) : e.2.den ∣ commonDen es := by
  induction es with
  | nil => simp at he
  | cons a ts ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

open OneMark.Continuous.Linear

def fixedBounds : Bounds := ⟨640,11,11,11,11⟩

def testBox (lo hi : Fin 4 → ℚ) (es : Weighted (List ℕ)) : Bool :=
  let ds := commonDen es
  check (prepare fixedBounds (es.map fun e => symExpr lo hi e.1)) (es.map fun e => scaledWeight e.2 ds)

private theorem linear_value (lo hi : Fin 4 → ℚ) (es : Weighted (List ℕ)) (N : ℕ)
    (hd : ∀ e ∈ es, e.2.den ∣ N) (x y z w : ℝ) :
    evalSum (es.map (fun e => symExpr lo hi e.1)) (es.map fun e => scaledWeight e.2 N) x y z w =
      N*weightedValue es (sym fun i => (lo i:ℝ)+![x,y,z,w] i*((hi i:ℝ)-lo i)) := by
  induction es with
  | nil => simp [evalSum,weightedValue]
  | cons e es ih =>
    change (scaledWeight e.2 N:ℝ)*(symExpr lo hi e.1).val x y z w +
      evalSum (es.map (fun e => symExpr lo hi e.1)) (es.map fun e => scaledWeight e.2 N) x y z w = _
    rw [scaledWeight_cast _ _ (hd _ (.head _)),symExpr_val,ih (fun a ha => hd a (.tail _ ha))]
    simp only [weightedValue,List.map_cons,List.sum_cons]
    ring

theorem testBox_sound (lo hi : Fin 4 → ℚ) (es : Weighted (List ℕ)) (ok : testBox lo hi es = true)
    (z : Fin 4 → ℝ) (hz : ∀ i, (lo i:ℝ) ≤ z i ∧ z i ≤ (hi i:ℝ)) :
    0 ≤ weightedValue es (sym z) := by
  choose t ht eq using fun i => Bernstein.mix_interval (hz i)
  have h := OneMark.Continuous.Linear.nonneg _ _ _ ok (ht 0) (ht 1) (ht 2) (ht 3)
  rw [linear_value lo hi es (commonDen es) (fun _ => den_mem)] at h
  have et : ![t 0,t 1,t 2,t 3] = t := by funext i; fin_cases i <;> rfl
  rw [et,show (fun i => (lo i:ℝ)+t i*((hi i:ℝ)-lo i)) = z from funext eq] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast den_pos es)

end MMSFormal.MomentTwelve.Fixed
