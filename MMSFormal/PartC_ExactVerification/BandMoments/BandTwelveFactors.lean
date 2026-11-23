import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveChoose
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveShapes
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveDraws

namespace MMSFormal.MomentTwelve.Band
open Finset
open MomentEight (shapeCoeff)
variable {R : Type*} [CommRing R]

abbrev Shape := List ℕ × List (ℕ × ℤ)
def shapes (l : ℕ) := (momentTable l).filter (fun e => e.1.all (fun i => decide (2 ≤ i)))

def headNum (j b : ℕ) (p u : R) := p^j * ∏ i ∈ range j, (1 - ((i+b:ℕ):R)*u)
def tailDen (j a : ℕ) (p u : R) := ∏ i ∈ range (12-j), (1-((j+i+a:ℕ):R)*p*u)

def weights (terms : List (ℕ × ℤ)) (a b : ℕ) (p u : R) : R :=
  (terms.map (fun e => (e.2:R)*headNum e.1 b p u*tailDen e.1 a p u)).sum

noncomputable def sym (sh : List ℕ) := symPower4 (fun i => (TwoMark.Archive.drawPowers sh).getD i 0)

theorem shape_bounds {l : ℕ} (hl : l ≤ 12) {e : Shape} (h : e ∈ shapes l) :
    2*e.1.length ≤ l ∧ ∀ v ∈ e.2, v.1 ≤ 12 := by
  have table : ∀ j : Fin 13, (shapes j).all (fun e =>
      decide (2*e.1.length ≤ j.val) && e.2.all (fun v => decide (v.1≤12))) = true := by decide +kernel
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (table ⟨l,by omega⟩) e h)
  exact ⟨of_decide_eq_true x,fun v hv => of_decide_eq_true (List.all_eq_true.mp y v hv)⟩

theorem tail_pos (n k a : ℕ) (hn : 12+a ≤ n) (hk : 0<k) :
    0 < tailDen 0 a ((k:ℝ)/n) (1/(k:ℝ)) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hK : 0<(k:ℝ) := by exact_mod_cast hk
  have hu : (k:ℝ)/n*(1/(k:ℝ))=1/n := by field_simp
  apply prod_pos
  intro i hi
  have hi' : i<12 := by simpa using hi
  change 0 < 1 - ((0+i+a:ℕ):ℝ)*((k:ℝ)/n)*(1/(k:ℝ))
  rw [mul_assoc,hu,mul_one_div]
  apply sub_pos.mpr ((div_lt_one hN).mpr ?_)
  exact_mod_cast (show 0+i+a<n by omega)

theorem weight_eq (n k a b : ℕ) (hn : 12+a≤n) (hk : 0<k) (hb : b≤k)
    (xs : List (ℕ × ℤ)) (hx : ∀ v ∈ xs, v.1 ≤ 12) :
    let p : ℝ := k/n
    let u : ℝ := 1/k
    weights xs a b p u = (shapeCoeff (n-a) (k-b) xs:ℝ)*tailDen 0 a p u := by
  dsimp only
  let p : ℝ := k/n
  let u : ℝ := 1/k
  have term (j : ℕ) (hj : j≤12) :
      headNum j b p u * tailDen j a p u =
      (((k-b).choose j : ℝ)/((n-a).choose j : ℝ)) * tailDen 0 a p u := by
    have pref := choose_ratio n k a b j (by omega) hk (by omega) hb (by omega)
    change _ * (∏ i ∈ range j, (1 - ((i+a:ℕ):ℝ)*p*u)) = headNum j b p u at pref
    have split : tailDen 0 a p u =
        (∏ i ∈ range j, (1 - ((i+a:ℕ):ℝ)*p*u)) * tailDen j a p u := by
      change (∏ i ∈ range 12, (1-((0+i+a:ℕ):ℝ)*p*u)) = _
      simp only [zero_add]
      conv_lhs => rw [show 12=j+(12-j) by omega,prod_range_add]
      rfl
    rw [←pref,split,mul_assoc]
  induction xs with
  | nil => simp [weights,shapeCoeff]
  | cons v vs ih =>
    obtain ⟨j,c⟩ := v
    have t := term j (hx _ List.mem_cons_self)
    have ih' := ih (fun v hv => hx _ (List.mem_cons_of_mem _ hv))
    simp only [weights,shapeCoeff,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,
      Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,add_mul] at ih' ⊢
    rw [ih']
    congr 1
    calc
      _ = (c:ℝ)*(headNum j b p u*tailDen j a p u) := by ring
      _ = _ := by rw [t]; ring

end MMSFormal.MomentTwelve.Band
