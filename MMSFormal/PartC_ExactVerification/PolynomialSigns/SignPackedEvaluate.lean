import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignArithmetic
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPackingModel

namespace MMSFormal.Certificates.SignPolynomial

/-- Evaluate the homogenized numerator directly, keeping its scalar and four
coordinate denominators as metadata. No lists of monomial coefficients are allocated. -/
structure FrScalar where
  n : ℤ
  k : ℕ+
  deg : Deg

def Deg.zval (a : Deg) (x v z d : ℤ) := (1+x)^a.x*(1+v)^a.v*(1+z)^a.z*(1+d)^a.d

def FrScalar.add (x v z d : ℤ) (a b : FrScalar) : FrScalar :=
  let m := a.deg.max b.deg
  let k := Nat.lcm a.k b.k
  ⟨(k/a.k : ℕ)*((m.sub a.deg).zval x v z d*a.n) + (k/b.k : ℕ)*((m.sub b.deg).zval x v z d*b.n),
   ⟨k,Nat.lcm_pos a.k.pos b.k.pos⟩,m⟩

def FrScalar.mul (a b : FrScalar) : FrScalar := ⟨a.n*b.n,a.k*b.k,a.deg.add b.deg⟩
def FrScalar.neg (absolute : Bool) (a : FrScalar) : FrScalar :=
  ⟨if absolute then a.n else -a.n,a.k,a.deg⟩
def FrScalar.one : FrScalar := ⟨1,1,{}⟩
def FrScalar.pow (a : FrScalar) : ℕ → FrScalar
  | 0 => FrScalar.one
  | 1 => a
  | n+2 => a.mul (a.pow (n+1))

def Expr.scalar (x v z d : ℤ) (absolute : Bool) : Expr → FrScalar
  | .const n k => ⟨if absolute then (n.natAbs : ℤ) else n, ⟨max 1 k,by omega⟩,{}⟩
  | .var 0 => ⟨x,1,{x:=1}⟩
  | .var 1 => ⟨v,1,{v:=1}⟩
  | .var 2 => ⟨z,1,{z:=1}⟩
  | .var 3 => ⟨d,1,{d:=1}⟩
  | .add a b => FrScalar.add x v z d (a.scalar x v z d absolute) (b.scalar x v z d absolute)
  | .mul a b => (a.scalar x v z d absolute).mul (b.scalar x v z d absolute)
  | .neg a => (a.scalar x v z d absolute).neg absolute
  | .pow a n => (a.scalar x v z d absolute).pow n

private def MetaEq (a : FrScalar) (b : Fr) := a.k = b.k ∧ a.deg = b.deg
private theorem meta_mul {a b : FrScalar} {p q : Fr} (h : MetaEq a p) (g : MetaEq b q) :
    MetaEq (a.mul b) (p.mul q) := by simp [MetaEq,Fr.mul,FrScalar.mul,h.1,h.2,g.1,g.2]
private theorem meta_pow {a : FrScalar} {p : Fr} (h : MetaEq a p) (n : ℕ) : MetaEq (a.pow n) (p.pow n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨rfl,rfl⟩
  | one => exact h
  | more n _ ih => exact meta_mul h ih

theorem scalar_meta (a : Expr) (x v z d : ℤ) (absolute : Bool) :
    (a.scalar x v z d absolute).k = a.compile.k ∧ (a.scalar x v z d absolute).deg = a.compile.deg := by
  change MetaEq _ _
  induction a with
  | const n k => exact ⟨rfl,rfl⟩
  | var i => fin_cases i <;> exact ⟨rfl,rfl⟩
  | add a b ha hb => simp [Expr.scalar,Expr.compile,MetaEq,Fr.add,FrScalar.add,ha.1,ha.2,hb.1,hb.2]
  | mul a b ha hb => exact meta_mul ha hb
  | neg a ha => exact ha
  | pow a n ha => exact meta_pow ha n

private theorem cast_zhorner {α : Type} (v : ℤ) (f : α → ℤ) (l : List α) :
    ((zhorner f v l : ℤ) : ℝ) = horner (fun t => (f t : ℝ)) (v : ℝ) l := by
  induction l with
  | nil => simp [zhorner,horner]
  | cons h t ih => simp [horner,zhorner,ih]

theorem cast_evalZ (p : P) (x v z d : ℤ) : ((evalZ x v z d p : ℤ):ℝ) = eval x v z d p := by
  simp only [evalZ,eval,cast_zhorner,id_eq]

private theorem cast_zval (a : Deg) (x v z d : ℤ) : ((a.zval x v z d : ℤ) : ℝ) = a.val x v z d := by
  simp [Deg.zval,Deg.val]

section
variable {x v z d : ℤ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hz : 0 ≤ z) (hd : 0 ≤ d)
include hx hv hz hd
private theorem scalar_signed_cast (a : Expr) : ((a.scalar x v z d false).n : ℝ) = eval x v z d a.compile.n := by
  have s := sound (x:=(x:ℝ)) (v:=(v:ℝ)) (z:=(z:ℝ)) (d:=(d:ℝ)) (by exact_mod_cast hx) (by exact_mod_cast hv) (by exact_mod_cast hz) (by exact_mod_cast hd)
  induction a with
  | const n k => simp [Expr.scalar,Expr.compile,s.const]
  | var i => fin_cases i <;> simp [Expr.scalar,Expr.compile]
  | neg a h => simp [Expr.scalar,Expr.compile,FrScalar.neg,Fr.neg,s.mul,s.const,h]
  | mul a b ha hb => simp [Expr.scalar,Expr.compile,FrScalar.mul,Fr.mul,s.mul,ha,hb]
  | add a b ha hb =>
    have ma := scalar_meta a x v z d false
    have mb := scalar_meta b x v z d false
    simp [Expr.scalar,Expr.compile,Fr.add,FrScalar.add,ma.1,ma.2,mb.1,mb.2,s.add,scale_eval' s,lift_eval s,cast_zval,ha,hb,-Int.natCast_ediv]
  | pow a n ha =>
    induction n using Nat.twoStepInduction with
    | zero => simp [Expr.scalar,Expr.compile,FrScalar.pow,FrScalar.one,Fr.pow,Fr.one,s.const]
    | one => exact ha
    | more n _ ih =>
      change (((a.scalar x v z d false).n * ((a.scalar x v z d false).pow (n+1)).n : ℤ):ℝ) = eval _ _ _ _ (ops.mul _ _)
      rw [Int.cast_mul,s.mul,ha]; congr 1

theorem scalar_signed (a : Expr) : evalZ x v z d a.compile.n = (a.scalar x v z d false).n := by
  apply Int.cast_injective (α:=ℝ)
  rw [cast_evalZ,scalar_signed_cast hx hv hz hd]
end

/-- Compact test with radix and slot dimensions calculated from the expression. -/
def Expr.packedPass (e : Expr) : Bool :=
  let h := e.scalar 1 1 1 1 true
  let bits := h.n.natAbs.log2+1
  let nx := h.deg.x+1
  let nv := h.deg.v+1
  let nz := h.deg.z+1
  let nd := h.deg.d+1
  let B : ℤ := 2^(bits+1)
  maskOK bits (nx*nv*nz*nd) (e.scalar (B^(nv*nz*nd)) (B^(nz*nd)) (B^nd) B false).n

end MMSFormal.Certificates.SignPolynomial
