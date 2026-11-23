import MMSFormal.PartB_AveragedMoments.SexticExpectation.QuarticCoefficients
import MMSFormal.PartC_ExactVerification.Bernstein.MomentTwelveBernstein

namespace MMSFormal.Edition24.Sextic.Uniform
open Finset MMSFormal.MomentTwelve.Bernstein

/-- A term of the universal numerator after clearing the positive common denominator.
The last index selects one of the seven sextic coefficients or the target. -/
structure Term where
  x : Fin 9
  t : Fin 7
  g : Nat
  coeff : Int

def terms0 : List Term :=
  [⟨4,4,0,120⟩,⟨4,4,2,120⟩,⟨4,4,7,-120⟩,⟨4,3,0,-154⟩,⟨4,3,2,-154⟩,⟨4,3,4,-60⟩,
   ⟨4,3,7,154⟩,⟨4,2,0,71⟩,⟨4,2,2,71⟩,⟨4,2,4,87⟩,⟨4,2,6,15⟩,⟨4,2,7,-71⟩,
   ⟨4,1,0,-14⟩,⟨4,1,2,-14⟩,⟨4,1,4,-30⟩,⟨4,1,6,-30⟩,⟨4,1,7,14⟩,⟨4,0,0,1⟩,
   ⟨4,0,2,1⟩,⟨4,0,4,3⟩,⟨4,0,6,15⟩,⟨4,0,7,-1⟩,⟨3,4,0,-240⟩,⟨3,4,2,-240⟩,
   ⟨3,4,7,240⟩,⟨3,3,0,308⟩,⟨3,3,2,308⟩,⟨3,3,4,120⟩,⟨3,3,7,-308⟩,⟨3,2,0,-142⟩,
   ⟨3,2,2,-142⟩,⟨3,2,4,-174⟩,⟨3,2,6,-30⟩,⟨3,2,7,142⟩,⟨3,1,0,28⟩,⟨3,1,2,28⟩,
   ⟨3,1,4,60⟩,⟨3,1,6,60⟩,⟨3,1,7,-28⟩,⟨3,0,0,-2⟩,⟨3,0,2,-2⟩,⟨3,0,4,-6⟩,
   ⟨3,0,6,-30⟩,⟨3,0,7,2⟩,⟨2,5,4,60⟩,⟨2,4,0,120⟩,⟨2,4,2,120⟩,⟨2,4,4,-147⟩,
   ⟨2,4,6,-75⟩,⟨2,4,7,-120⟩,⟨2,3,0,-154⟩,⟨2,3,2,-154⟩,⟨2,3,4,57⟩,⟨2,3,6,195⟩,
   ⟨2,3,7,154⟩,⟨2,2,0,71⟩,⟨2,2,2,71⟩,⟨2,2,4,54⟩,⟨2,2,6,-150⟩,⟨2,2,7,-71⟩,
   ⟨2,1,0,-14⟩,⟨2,1,2,-14⟩,⟨2,1,4,-27⟩,⟨2,1,6,15⟩,⟨2,1,7,14⟩,⟨2,0,0,1⟩,
   ⟨2,0,2,1⟩,⟨2,0,4,3⟩,⟨2,0,6,15⟩,⟨2,0,7,-1⟩,⟨1,5,4,-60⟩,⟨1,4,4,147⟩,
   ⟨1,4,6,75⟩,⟨1,3,4,-117⟩,⟨1,3,6,-195⟩,⟨1,2,4,33⟩,⟨1,2,6,165⟩,⟨1,1,4,-3⟩,
   ⟨1,1,6,-45⟩,⟨0,6,6,60⟩,⟨0,5,6,-210⟩,⟨0,4,6,270⟩,⟨0,3,6,-150⟩,⟨0,2,6,30⟩]

def terms1 : List Term :=
  [⟨5,3,3,120⟩,⟨5,2,3,-94⟩,⟨5,2,5,-100⟩,⟨5,1,3,24⟩,⟨5,1,5,120⟩,⟨5,0,3,-2⟩,
   ⟨5,0,5,-20⟩,⟨4,3,3,-300⟩,⟨4,2,3,235⟩,⟨4,2,5,250⟩,⟨4,1,3,-60⟩,⟨4,1,5,-300⟩,
   ⟨4,0,3,5⟩,⟨4,0,5,50⟩,⟨3,4,5,100⟩,⟨3,3,3,240⟩,⟨3,3,5,-220⟩,⟨3,2,3,-188⟩,
   ⟨3,2,5,-60⟩,⟨3,1,3,48⟩,⟨3,1,5,220⟩,⟨3,0,3,-4⟩,⟨3,0,5,-40⟩,⟨2,4,5,-150⟩,
   ⟨2,3,3,-60⟩,⟨2,3,5,330⟩,⟨2,2,3,47⟩,⟨2,2,5,-160⟩,⟨2,1,3,-12⟩,⟨2,1,5,-30⟩,
   ⟨2,0,3,1⟩,⟨2,0,5,10⟩,⟨1,4,5,50⟩,⟨1,3,5,-110⟩,⟨1,2,5,70⟩,⟨1,1,5,-10⟩]

def terms2 : List Term :=
  [⟨6,2,4,120⟩,⟨6,1,4,-54⟩,⟨6,1,6,-130⟩,⟨6,0,4,6⟩,⟨6,0,6,130⟩,⟨5,2,4,-360⟩,
   ⟨5,1,4,162⟩,⟨5,1,6,390⟩,⟨5,0,4,-18⟩,⟨5,0,6,-390⟩,⟨4,3,4,20⟩,⟨4,3,6,150⟩,
   ⟨4,2,4,371⟩,⟨4,2,6,-315⟩,⟨4,1,4,-170⟩,⟨4,1,6,-250⟩,⟨4,0,4,19⟩,⟨4,0,6,415⟩,
   ⟨3,3,4,-40⟩,⟨3,3,6,-300⟩,⟨3,2,4,-142⟩,⟨3,2,6,630⟩,⟨3,1,4,70⟩,⟨3,1,6,-150⟩,
   ⟨3,0,4,-8⟩,⟨3,0,6,-180⟩,⟨2,5,6,-20⟩,⟨2,4,6,75⟩,⟨2,3,4,20⟩,⟨2,3,6,85⟩,
   ⟨2,2,4,11⟩,⟨2,2,6,-330⟩,⟨2,1,4,-8⟩,⟨2,1,6,165⟩,⟨2,0,4,1⟩,⟨2,0,6,25⟩,
   ⟨1,5,6,20⟩,⟨1,4,6,-75⟩,⟨1,3,6,65⟩,⟨1,2,6,15⟩,⟨1,1,6,-25⟩]

def terms3 : List Term :=
  [⟨7,1,5,120⟩,⟨7,0,5,-24⟩,⟨6,1,5,-420⟩,⟨6,0,5,84⟩,⟨5,2,5,50⟩,⟨5,1,5,540⟩,
   ⟨5,0,5,-110⟩,⟨4,2,5,-125⟩,⟨4,1,5,-300⟩,⟨4,0,5,65⟩,⟨3,2,5,100⟩,⟨3,1,5,60⟩,
   ⟨3,0,5,-16⟩,⟨2,2,5,-25⟩,⟨2,0,5,1⟩]

def terms4 : List Term :=
  [⟨8,0,6,120⟩,⟨7,0,6,-480⟩,⟨6,1,6,90⟩,⟨6,0,6,750⟩,⟨5,1,6,-270⟩,⟨5,0,6,-570⟩,
   ⟨4,3,6,-4⟩,⟨4,2,6,11⟩,⟨4,1,6,286⟩,⟨4,0,6,211⟩,⟨3,3,6,8⟩,⟨3,2,6,-22⟩,
   ⟨3,1,6,-122⟩,⟨3,0,6,-32⟩,⟨2,3,6,-4⟩,⟨2,2,6,11⟩,⟨2,1,6,16⟩,⟨2,0,6,1⟩]

private def realTerms (x t : ℝ) (g : ℕ → ℚ) (terms : List Term) : ℝ :=
  (terms.map (fun a => (a.coeff:ℝ)*g a.g*x^a.x.val*t^a.t.val)).sum

def denominator (x t : ℝ) := (x*(1-x))^2*(1-2*t)*(1-3*t)*(1-4*t)*(1-5*t)

noncomputable def realQuartic (x t : ℝ) (g : ℕ → ℚ) (z : ℝ) : ℝ :=
  let v := x*(1-x)
  let c := v/(1-t)
  let h := (v-t+t^2)/((1-2*t)*(1-3*t))
  let j := (v-2*t+4*t^2)/((1-4*t)*(1-5*t))
  let r₁ := (1-2*x)/(1-2*t)
  let r₂ := (1-2*x)/(1-4*t)
  ((g 0:ℝ)+g 2+3*g 4*h/c+15*g 6*h*j/c^2) +
    (g 3*r₁+10*g 5*(h/c)*r₂)*z +
    (g 4*(1-6*h)+5*g 6*(h/c)*(5-26*j))*z^2 +
    (g 5*(r₁-12*h*r₂))*z^3 +
    (g 6*(1-30*h+120*h*j))*z^4

set_option maxHeartbeats 2000000 in
private theorem numerator (x t z : ℝ) (g : ℕ → ℚ)
    (hx : 0 < x) (hx' : x < 1) (ht : t < 1/5) :
    realTerms x t g terms0 + realTerms x t g terms1*z + realTerms x t g terms2*z^2 +
      realTerms x t g terms3*z^3 + realTerms x t g terms4*z^4 =
      denominator x t*(realQuartic x t g z-g 7) := by
  have nz₁ : 1-t ≠ 0 := by linarith
  have nz₂ : 1-2*t ≠ 0 := by linarith
  have nz₃ : 1-3*t ≠ 0 := by linarith
  have nz₄ : 1-4*t ≠ 0 := by linarith
  have nz₅ : 1-5*t ≠ 0 := by linarith
  have nx : 1-x ≠ 0 := by linarith
  let v := x*(1-x)
  let r := 1-2*x
  let f₂ := 1-2*t
  let f₃ := 1-3*t
  let f₄ := 1-4*t
  let f₅ := 1-5*t
  let h := v-t+t^2
  let j := v-2*t+4*t^2
  have h0 : realTerms x t g terms0 = ((g 0:ℝ)+g 2-g 7)*v^2*(f₂*f₃)*(f₄*f₅)+3*(g 4:ℝ)*h*(f₄*f₅)*v*(1-t)+15*(g 6:ℝ)*h*j*(1-t)^2 := by
    norm_num [realTerms,terms0,v,r,f₂,f₃,f₄,f₅,h,j,Fin.coe_ofNat_eq_mod] <;> ring
  have h1 : realTerms x t g terms1 = r*((g 3:ℝ)*v^2*f₃*(f₄*f₅)+10*(g 5:ℝ)*h*(1-t)*v*f₅) := by
    norm_num [realTerms,terms1,v,r,f₂,f₃,f₄,f₅,h,j,Fin.coe_ofNat_eq_mod] <;> ring
  have h2 : realTerms x t g terms2 = (g 4:ℝ)*v^2*(f₄*f₅)*(f₂*f₃-6*h)+5*(g 6:ℝ)*h*(1-t)*v*(5*(f₄*f₅)-26*j) := by
    norm_num [realTerms,terms2,v,r,f₂,f₃,f₄,f₅,h,j,Fin.coe_ofNat_eq_mod] <;> ring
  have h3 : realTerms x t g terms3 = (g 5:ℝ)*r*v^2*(f₃*(f₄*f₅)-12*h*f₅) := by
    norm_num [realTerms,terms3,v,r,f₂,f₃,f₄,f₅,h,j,Fin.coe_ofNat_eq_mod] <;> ring
  have h4 : realTerms x t g terms4 = (g 6:ℝ)*v^2*(f₂*f₃*(f₄*f₅)-30*h*(f₄*f₅)+120*h*j) := by
    norm_num [realTerms,terms4,v,r,f₂,f₃,f₄,f₅,h,j,Fin.coe_ofNat_eq_mod] <;> ring
  rw [h0,h1,h2,h3,h4]
  let c := v/(1-t)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hx.ne' nx) nz₁
  change _ = v^2*f₂*f₃*f₄*f₅*(
    (((g 0:ℝ)+g 2+3*g 4*(h/(f₂*f₃))/c+15*g 6*(h/(f₂*f₃))*(j/(f₄*f₅))/c^2)+
    (g 3*(r/f₂)+10*g 5*((h/(f₂*f₃))/c)*(r/f₄))*z+
    (g 4*(1-6*(h/(f₂*f₃)))+5*g 6*((h/(f₂*f₃))/c)*(5-26*(j/(f₄*f₅))))*z^2+
    (g 5*(r/f₂-12*(h/(f₂*f₃))*(r/f₄)))*z^3+
    (g 6*(1-30*(h/(f₂*f₃))+120*(h/(f₂*f₃))*(j/(f₄*f₅))))*z^4)-g 7)
  have ve : v ≠ 0 := mul_ne_zero hx.ne' nx
  dsimp only [c]
  field_simp [ve,nz₁,show f₂ ≠ 0 from nz₂,show f₃ ≠ 0 from nz₃,show f₄ ≠ 0 from nz₄,show f₅ ≠ 0 from nz₅]
  <;> push_cast <;> ring

private def ord (l u T : ℚ) (i : Fin 9) (j : Fin 7) (g : ℕ → ℚ) (ts : List Term) : ℚ :=
  (ts.map (fun a => a.coeff*g a.g*powerControl 8 l u i a.x.val*powerControl 6 0 T j a.t.val)).sum

def control (l u T : ℚ) (i : Fin 9) (j : Fin 7) (g : ℕ → ℚ) : Q4 :=
  ⟨ord l u T i j g terms0,ord l u T i j g terms1,ord l u T i j g terms2,
   ord l u T i j g terms3,ord l u T i j g terms4⟩

private noncomputable def avg (ξ τ : ℝ) : (Fin 9 → Fin 7 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, basis 8 ξ i * ∑ j, basis 6 τ j * f i j
  map_add' f g := by simp [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r f := by simp [Pi.smul_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]

private theorem avg_nonneg {ξ τ : ℝ} (hξ : 0 ≤ ξ ∧ ξ ≤ 1) (hτ : 0 ≤ τ ∧ τ ≤ 1)
    {f : Fin 9 → Fin 7 → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ avg ξ τ f := by
  change 0 ≤ ∑ i, basis 8 ξ i * ∑ j, basis 6 τ j * f i j
  exact sum_nonneg fun i _ => mul_nonneg (nonneg hξ i) (sum_nonneg fun j _ => mul_nonneg (nonneg hτ j) (h i j))

private theorem ord_recover (l u T : ℚ) (g : ℕ → ℚ) (ξ τ : ℝ) (ts : List Term) :
    avg ξ τ (fun i j => (ord l u T i j g ts:ℝ)) = realTerms (l+ξ*((u:ℝ)-l)) (τ*T) g ts := by
  induction ts with
  | nil => simp [ord,realTerms,avg]
  | cons e es ih =>
    have he (i : Fin 9) (j : Fin 7) :
        (ord l u T i j g (e::es):ℝ) =
          (e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ)*(powerControl 6 0 T j e.t:ℝ)+
            ord l u T i j g es := by simp [ord]
    simp_rw [he]
    rw [show (fun (i : Fin 9) (j : Fin 7) => (e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ)*
          (powerControl 6 0 T j e.t:ℝ)+(ord l u T i j g es:ℝ)) =
        (fun (i : Fin 9) (j : Fin 7) => (e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ)*
          (powerControl 6 0 T j e.t:ℝ)) + (fun i j => (ord l u T i j g es:ℝ)) by rfl, map_add,ih]
    have tx := recover 8 l u ξ e.x (by omega)
    have ty := recover 6 0 T τ e.t (by omega)
    simp only [Rat.cast_zero,sub_zero,zero_add] at ty
    simp only [realTerms,List.map_cons,List.sum_cons,add_left_inj]
    simp only [avg,LinearMap.coe_mk,AddHom.coe_mk]
    simp_rw [show ∀ i j, basis 6 τ j*((e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ)*(powerControl 6 0 T j e.t:ℝ)) =
        ((e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ))*(basis 6 τ j*(powerControl 6 0 T j e.t:ℝ)) by intros; ring,
      ←mul_sum,ty]
    simp_rw [show ∀ i, basis 8 ξ i*(((e.coeff:ℝ)*g e.g*(powerControl 8 l u i e.x:ℝ))*(τ*T)^e.t.val) =
        ((e.coeff:ℝ)*g e.g*(τ*T)^e.t.val)*(basis 8 ξ i*(powerControl 8 l u i e.x:ℝ)) by intros; ring]
    rw [←mul_sum,tx]; ring

theorem uniform_quartic {l u T U : ℚ} {g : ℕ → ℚ}
    (checks : ∀ i j, (control l u T i j g).below U = true) {x t z : ℝ}
    (hx : (l:ℝ) ≤ x ∧ x ≤ u) (ht : 0 ≤ t ∧ t ≤ T) (hz : z ≤ U)
    (x0 : 0 < x) (x1 : x < 1) (t5 : t < 1/5) : (g 7:ℝ) ≤ realQuartic x t g z := by
  obtain ⟨ξ,hξ,xx⟩ := mix_interval hx
  obtain ⟨τ,hτ,tt⟩ := mix_interval (lo:=0) (hi:=T) (x:=t) (by simpa using ht)
  simp only [Rat.cast_zero,sub_zero,zero_add] at tt
  have pos := avg_nonneg hξ hτ (fun i j => Q4.below_valid (checks i j) hz)
  let K (ts : List Term) : Fin 9 → Fin 7 → ℝ := fun i j => (ord l u T i j g ts:ℝ)
  have split : (fun i j => (control l u T i j g).val z) =
      K terms0 + z • K terms1 + z^2 • K terms2 + z^3 • K terms3 + z^4 • K terms4 := by
    funext i j
    simp only [Q4.val,control,K,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [split] at pos
  simp only [map_add,map_smul,smul_eq_mul,K,ord_recover,xx,tt] at pos
  have nu := numerator x t z g x0 x1 t5
  have den : 0 < denominator x t := by
    unfold denominator
    have h₂ : 0 < 1-2*t := by linarith
    have h₃ : 0 < 1-3*t := by linarith
    have h₄ : 0 < 1-4*t := by linarith
    have h₅ : 0 < 1-5*t := by linarith
    have hx' : 0 < 1-x := by linarith
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [nu,pos]) den)

end MMSFormal.Edition24.Sextic.Uniform
