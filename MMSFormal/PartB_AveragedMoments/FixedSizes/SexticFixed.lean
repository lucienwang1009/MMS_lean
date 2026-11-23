import MMSFormal.PartB_AveragedMoments.SexticExpectation.Geometry
import MMSFormal.PartB_AveragedMoments.SexticExpectation.HermiteMinorants
import MMSFormal.PartB_AveragedMoments.SexticExpectation.QuarticCoefficients

namespace MMSFormal.Edition24.Sextic
open MMS.Sampling OneMark

namespace Fixed
private def cq (m s : ℚ) : ℚ := s*(m-s)/(m*(m-1))
private def hq (m s : ℚ) : ℚ := (s-1)*(m-s-1)/((m-2)*(m-3))
private def jq (m s : ℚ) : ℚ := (s-2)*(m-s-2)/((m-4)*(m-5))
private def rq (m s i : ℚ) : ℚ := (m-2*s)/(m-2*i)

/-- The rational power coefficients of Q minus its target. -/
private def score (m s : ℕ) (q : ℚ) (p : List ℚ) : Q4 :=
  let g := fun i => p.getD i 0
  let c := cq m s
  let h := hq m s
  let j := jq m s
  ⟨g 0+g 2+3*g 4*h/c+15*g 6*h*j/c^2-q,
   g 3*rq m s 1+10*g 5*(h/c)*rq m s 2,
   g 4*(1-6*h)+5*g 6*(h/c)*(5-26*j),
   g 5*(rq m s 1-12*h*rq m s 2),g 6*(1-30*h+120*h*j)⟩

private theorem score_eq (m s : ℕ) (q : ℚ) (g : List ℚ) (z : ℝ) :
    (score m s q g).val z = quartic m s (Hermite.coeffs g) z-q := by
  norm_num [Q4.val,score,quartic,Hermite.coeffs,cq,hq,jq,rq,varianceCoeff,fourthCoeff,jCoeff,skew]
  ring

structure Row where
  n : ℕ
  k : ℕ
  lo : ℚ
  hi : ℚ
  cap : ℚ
  w : ℚ
  U : ℚ
  b : ℚ
  e : ℚ
  deriving DecidableEq

namespace Row

def ofEntry (n k column w U : ℕ) : Row :=
  ⟨n,k,(13+2*(column:ℚ))/10,(15+2*(column:ℚ))/10,
   if column=0 then 7/10 else 3/4,(w:ℚ)/100,(U:ℚ)/100,
   if column=0 then 5/4 else 1,if column=0 then 7/2 else 3⟩

private def geometry (r : Row) : Bool :=
  let c := cq (r.n-1:ℕ) r.k
  let V := c/cq r.n r.k
  let R := c*(1+1/((r.n-1:ℕ):ℚ))
  let a := (r.k:ℚ)/((r.n-1:ℕ):ℚ)
  let t := 1/((r.n-1:ℕ):ℚ)
  decide (0 ≤ r.lo ∧ 0 ≤ a ∧ 0 ≤ R ∧ 0 ≤ r.w ∧ 0 ≤ r.U ∧
    r.w^2*(V-R*r.lo^2) ≤ (a*r.lo)^2 ∧
    (r.cap-t*r.lo)^2 ≤ r.U^2*(V-R*r.lo^2) ∧ (r.cap-t*r.hi)^2 ≤ r.U^2*(V-R*r.hi^2))

def test (r : Row) : Bool :=
  let m := r.n-1
  let g := Hermite.sextic r.w r.b r.e
  decide (g.getD 6 0 ≤ 0 ∧ 4*jq m r.k ≤ 1) &&
  Hermite.test r.w r.b r.e && (score m r.k ((r.k:ℚ)/(r.n-r.k:ℚ)) g).below r.U && r.geometry

private theorem scales {r : Row} (pass : r.geometry = true) {M D σ : ℝ} (hm : M ≤ r.cap)
    (dl : (r.lo:ℝ) ≤ D) (dh : D ≤ r.hi) (hs : 0 < σ)
    (var : σ^2 = varianceCoeff (r.n-1) r.k*energy r.n r.k (-D)) :
    r.w*σ ≤ mean r.n r.k (-D) false ∧ M+(-D)/((r.n-1:ℕ):ℝ) ≤ r.U*σ := by
  let m := r.n-1
  let V := cq m r.k/cq r.n r.k
  let R := cq m r.k*(1+1/(m:ℚ))
  let a := (r.k:ℚ)/m
  let t := 1/(m:ℚ)
  let w := r.w
  let U := r.U
  let l := r.lo
  let u := r.hi
  let cap := r.cap
  change decide (0 ≤ l ∧ 0 ≤ a ∧ 0 ≤ R ∧ 0 ≤ w ∧ 0 ≤ U ∧ w^2*(V-R*l^2) ≤ (a*l)^2 ∧
    (cap-t*l)^2 ≤ U^2*(V-R*l^2) ∧ (cap-t*u)^2 ≤ U^2*(V-R*u^2)) = true at pass
  have hp : (0:ℝ) ≤ l ∧ (0:ℝ) ≤ a ∧ (0:ℝ) ≤ R ∧ (0:ℝ) ≤ w ∧ (0:ℝ) ≤ U ∧
      (w:ℝ)^2*(V-R*(l:ℝ)^2) ≤ ((a:ℝ)*l)^2 ∧
      ((cap:ℝ)-t*l)^2 ≤ (U:ℝ)^2*(V-R*(l:ℝ)^2) ∧
      ((cap:ℝ)-t*u)^2 ≤ (U:ℝ)^2*(V-R*(u:ℝ)^2) := by exact_mod_cast of_decide_eq_true pass
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hp
  have ve : σ^2 = V-(R:ℝ)*D^2 := by
    rw [var]
    simp [V,R,cq,m,energy,varianceCoeff,div_eq_mul_inv]
    ring
  have prob := scale_bounds hm dl dh h1 h2 h3 h4 h5 hs ve h6 h7 h8
  convert prob using 2 <;> simp [a,t,m,mean,div_eq_mul_inv] <;> ring

theorem population {α : Type*} [DecidableEq α] {r : Row} (pass : r.test = true)
    (P : TwoMark.Population α r.n r.k) (hM : P.M ≤ r.cap) (lo : (r.lo:ℝ) ≤ P.D)
    (hi : P.D ≤ r.hi) : (r.k:ℝ)/r.n ≤ P.F := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨hg,hj⟩,hermite⟩,quart⟩,geo⟩ := pass
  have d0 : 0 ≤ r.lo := (of_decide_eq_true geo).1
  apply omission P (Hermite.coeffs (Hermite.sextic r.w r.b r.e)) ((by exact_mod_cast d0 : (0:ℝ) ≤ r.lo).trans lo)
  · change (((Hermite.sextic r.w r.b r.e).getD 6 0 : ℚ) : ℝ) ≤ 0
    exact_mod_cast hg
  · simp only [jq] at hj
    unfold jCoeff
    exact_mod_cast hj
  · exact Hermite.minorant hermite
  · intro z hz
    have h := Q4.below_valid quart hz
    rw [score_eq] at h
    push_cast at h
    linarith only [h]
  · exact fun σ hs he => scales geo hM lo hi hs he

end Row

def rows : List Row :=
  [Row.ofEntry 33 8 1 45 105, Row.ofEntry 33 8 2 50 126,
   Row.ofEntry 35 8 0 36 86, Row.ofEntry 35 8 1 45 103, Row.ofEntry 35 8 2 50 121,
   Row.ofEntry 37 8 0 34 85, Row.ofEntry 37 8 1 40 101, Row.ofEntry 37 8 2 50 117,
   Row.ofEntry 37 9 1 45 106, Row.ofEntry 37 9 2 50 127,
   Row.ofEntry 38 9 0 38 87, Row.ofEntry 38 9 1 45 105, Row.ofEntry 38 9 2 50 124,
   Row.ofEntry 40 9 0 35 86, Row.ofEntry 40 9 1 40 103, Row.ofEntry 40 9 2 50 120,
   Row.ofEntry 41 10 1 45 106, Row.ofEntry 41 10 2 50 128,
   Row.ofEntry 43 10 0 37 87, Row.ofEntry 43 10 1 45 104, Row.ofEntry 43 10 2 50 123]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : rows.all Row.test = true := by decide +kernel

/-- The 21 fixed-size entries of the omission table, evaluated on real populations. -/
theorem population {α : Type*} [DecidableEq α] {r : Row} (mem : r ∈ rows)
    (P : TwoMark.Population α r.n r.k) (hM : P.M ≤ r.cap) (lo : (r.lo:ℝ) ≤ P.D)
    (hi : P.D ≤ r.hi) : (r.k:ℝ)/r.n ≤ P.F :=
  r.population (List.all_eq_true.mp checked r mem) P hM lo hi

end Fixed
end MMSFormal.Edition24.Sextic
