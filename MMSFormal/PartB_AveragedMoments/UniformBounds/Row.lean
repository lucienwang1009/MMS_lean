import MMSFormal.PartB_AveragedMoments.UniformBounds.BernsteinControls
import MMSFormal.PartB_AveragedMoments.UniformBounds.Geometry
import MMSFormal.PartB_AveragedMoments.SexticExpectation.HermiteMinorants

namespace MMSFormal.Edition24.Sextic.Uniform
open MMS.Sampling OneMark
structure Row where
  l : ℚ
  u : ℚ
  K : ℕ
  d : ℚ
  e : ℚ
  cap : ℚ
  w : ℚ
  U : ℚ
  b : ℚ
  node : ℚ
  deriving DecidableEq

namespace Row

def T (r : Row) := r.u/(r.K-r.u)
def upperX (r : Row) := r.u*(1+r.T)
def g (r : Row) := Hermite.sextic r.w r.b r.node
def coeff (r : Row) (i : ℕ) := if i=7 then r.u/(1-r.u) else r.g.getD i 0

def guard (r : Row) : Bool :=
  decide (0 < r.l ∧ r.l ≤ r.u ∧ r.u ≤ 1/4 ∧ r.u < r.K ∧ r.T ≤ 1/10 ∧ r.upperX ≤ 1/3 ∧
    0 ≤ r.d ∧ 0 ≤ r.U ∧ r.g.getD 6 0 ≤ 0 ∧
    r.w^2*(1-r.l*(1-r.l)*r.d^2) ≤ (r.l*r.d)^2 ∧
    r.cap^2 ≤ r.U^2*(1-r.u*(1-r.u)*(1+r.T)^2*r.e^2)) && Hermite.test r.w r.b r.node

def checked (r : Row) : Bool :=
  decide (∀ i j, (control r.l r.upperX r.T i j r.coeff).below r.U = true)

set_option maxHeartbeats 2000000 in
theorem population {α : Type*} [DecidableEq α] {n k : ℕ} (r : Row)
    (guarded : r.guard = true) (passed : r.checked = true) (P : TwoMark.Population α n k)
    (rank : r.K ≤ k) (pl : (r.l:ℝ) ≤ (k:ℝ)/n) (pu : (k:ℝ)/n ≤ r.u)
    (hM : P.M ≤ r.cap) (hD : (r.d:ℝ) ≤ P.D) (hD' : P.D ≤ r.e) : (k:ℝ)/n ≤ P.F := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at guarded
  obtain ⟨⟨lpos,lu,u4,uK,tbound,xbound,dnon,Unon,gle,glo,ghi⟩,hermite⟩ := guarded
  let m := n-1
  let p := (k:ℝ)/n
  let x := (k:ℝ)/m
  let t := 1/(m:ℝ)
  have hrank := P.rank
  have hfour := P.four
  have M0 : 0 < (m:ℝ) := by dsimp [m]; exact_mod_cast (show 0 < n-1 by omega)
  have N0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have N : (n:ℝ) = m+1 := by exact_mod_cast (show n=m+1 by dsimp [m]; omega)
  have l0 : (0:ℝ) < r.l := by exact_mod_cast lpos
  have uMax : (r.u:ℝ) ≤ 1/4 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 u4
  have Klo : (r.u:ℝ) < r.K := by exact_mod_cast uK
  have vpos : 0 < p := l0.trans_le pl
  have pn : (k:ℝ) = p*n := by dsimp [p]; field_simp
  have t0 : 0 < t := div_pos (by norm_num) M0
  have xm : x = p*(1+t) := by dsimp [x,t]; rw [pn,N]; field_simp [M0.ne'] <;> ring
  have kt : (k:ℝ)*t = x := by dsimp [x,t] <;> ring
  have tT : t ≤ r.T := by
    simp only [T,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
    apply (le_div_iff₀ (sub_pos.mpr Klo)).mpr
    have kK : (r.K:ℝ) ≤ k := by exact_mod_cast rank
    nlinarith only [mul_le_mul_of_nonneg_right kK t0.le,kt,xm,mul_le_mul_of_nonneg_right pu t0.le,pu]
  have tmax : t ≤ 1/10 := tT.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 tbound)
  have xlo : (r.l:ℝ) ≤ x := by rw [xm]; nlinarith only [pl,mul_nonneg vpos.le t0.le]
  have xu : x ≤ r.upperX := by
    rw [xm]
    simp only [upperX,Rat.cast_mul,Rat.cast_add,Rat.cast_one]
    exact mul_le_mul pu (by linarith) (by linarith) (vpos.le.trans pu)
  have xmax : x ≤ 1/3 := xu.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 xbound)
  have x0 := l0.trans_le xlo
  let v := x*(1-x)
  have v0 : 0 < v := mul_pos x0 (by linarith)
  have vup : v ≤ 2/9 := by dsimp [v]; nlinarith only [mul_nonneg (sub_nonneg.mpr xmax) (show 0 ≤ 2/3-x by linarith)]
  have th₂ : 0 < 1-2*t := by linarith
  have th₃ : 0 < 1-3*t := by linarith
  have th₄ : 0 < 1-4*t := by linarith
  have th₅ : 0 < 1-5*t := by linarith
  have t1 : 0 < 1-t := by linarith
  have cm : varianceCoeff m k = v/(1-t) := by
    dsimp [varianceCoeff,v,x,t]; field_simp [M0.ne'] <;> ring
  have cn : varianceCoeff n k = p*(1-p)*(1+t) := by
    unfold varianceCoeff
    rw [pn,N]
    dsimp [t]; field_simp [M0.ne', show (m:ℝ)+1 ≠ 0 by linarith] <;> ring
  have rowFactor (s : ℕ) : skew m k s = (1-2*x)/(1-2*(s:ℝ)*t) := by
    unfold skew; dsimp [x,t]; field_simp [M0.ne'] <;> ring
  have h : fourthCoeff m k = (v-t+t^2)/((1-2*t)*(1-3*t)) := by
    dsimp [fourthCoeff,v,x,t]; field_simp [M0.ne'] <;> ring
  have j : jCoeff m k = (v-2*t+4*t^2)/((1-4*t)*(1-5*t)) := by
    dsimp [jCoeff,v,x,t]; field_simp [M0.ne'] <;> ring
  have jbound : 4*jCoeff m k ≤ 1 := by
    rw [j,←mul_div_assoc,div_le_one (mul_pos th₄ th₅)]
    nlinarith only [vup,tmax,sq_nonneg t]
  have p1 : p < 1 := by linarith
  have qeq : (k:ℝ)/((n:ℝ)-k) = p/(1-p) := by
    rw [pn]; field_simp [N0.ne',show 1-p ≠ 0 by linarith,show (n:ℝ)-p*n ≠ 0 by nlinarith only [mul_pos N0 (sub_pos.mpr p1)]] <;> ring
  have odds : p/(1-p) ≤ (r.coeff 7:ℝ) := by
    norm_num [coeff]
    apply (div_le_div_iff₀ (sub_pos.mpr p1) (by linarith : 0 < 1-(r.u:ℝ))).mpr
    linarith only [pu]
  have D0 : 0 ≤ P.D := (by exact_mod_cast dnon : (0:ℝ) ≤ r.d).trans hD
  apply omission P (Hermite.coeffs r.g) D0 _ jbound (Hermite.minorant hermite)
  · intro z hz
    have H := uniform_quartic (of_decide_eq_true passed) ⟨xlo,xu⟩ ⟨t0.le,tT⟩ hz x0 (by linarith) (by linarith)
    rw [qeq]; refine (odds.trans H).trans_eq ?_
    change realQuartic x t r.coeff z = quartic m k (Hermite.coeffs r.g) z
    unfold realQuartic quartic
    rw [cm,h,j,rowFactor,rowFactor]
    norm_num [coeff,Hermite.coeffs,v]
    <;> push_cast <;> ring
  · intro σ hs var
    let C := (1-p*(1+t))/((1-t)*(1-p))
    have rat : varianceCoeff m k/varianceCoeff n k = C := by
      rw [cm,cn]; dsimp [v,C]; rw [xm]
      field_simp [vpos.ne',(sub_pos.mpr p1).ne',t1.ne',show 1+t ≠ 0 by linarith] <;> ring
    obtain ⟨c0,c1⟩ := correction vpos.le (pu.trans uMax) t0.le tmax
    have var' : σ^2 = C*(1-p*(1-p)*(1+t)^2*P.D^2) := by
      rw [var]
      dsimp only [energy]
      change varianceCoeff m k*(1/varianceCoeff n k - (-P.D)^2 - (-P.D)^2/m) = _
      rw [←rat,cn,neg_sq]
      dsimp [t]
      field_simp [vpos.ne',(sub_pos.mpr p1).ne',M0.ne',show (m:ℝ)+1 ≠ 0 by linarith] <;> ring
    have geom := std_bounds (w := (r.w:ℝ)) (U := (r.U:ℝ)) l0.le pl pu uMax t0.le tT (by exact_mod_cast dnon) hD hD' hM
      (by exact_mod_cast Unon) hs c0 c1 var' (by exact_mod_cast glo) (by exact_mod_cast ghi)
    constructor
    · apply geom.1.trans_eq
      rw [←xm]; dsimp [mean,x,m] <;> ring
    · apply le_trans _ geom.2
      dsimp [t,m] <;> ring_nf <;> exact le_rfl
  · change (((r.g.getD 6 0):ℚ):ℝ) ≤ 0
    exact_mod_cast gle

end Row
end MMSFormal.Edition24.Sextic.Uniform
