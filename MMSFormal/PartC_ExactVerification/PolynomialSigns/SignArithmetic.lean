import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MMSFormal.Certificates.SignPolynomial

/-- The four powers of the coordinate denominators 1+x. -/
@[ext] structure Deg where
  x : ℕ := 0
  v : ℕ := 0
  z : ℕ := 0
  d : ℕ := 0
  deriving Repr, DecidableEq

def Deg.add (a b : Deg) : Deg := ⟨a.x+b.x,a.v+b.v,a.z+b.z,a.d+b.d⟩
def Deg.max (a b : Deg) : Deg := ⟨Nat.max a.x b.x,Nat.max a.v b.v,Nat.max a.z b.z,Nat.max a.d b.d⟩
def Deg.sub (a b : Deg) : Deg := ⟨a.x-b.x,a.v-b.v,a.z-b.z,a.d-b.d⟩
def Deg.val (a : Deg) (x v z d : ℝ) := (1+x)^a.x*(1+v)^a.v*(1+z)^a.z*(1+d)^a.d

def Deg.le (a b : Deg) := a.x ≤ b.x ∧ a.v ≤ b.v ∧ a.z ≤ b.z ∧ a.d ≤ b.d
private theorem Deg.val_add (a b : Deg) (x v z d : ℝ) :
    (a.add b).val x v z d = a.val x v z d * b.val x v z d := by simp [Deg.val,Deg.add,pow_add]; ring
private theorem Deg.val_pos (a : Deg) {x v z d : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    0 < a.val x v z d := by unfold Deg.val; positivity
private theorem Deg.val_lift {a b : Deg} (h : a.le b) (x v z d : ℝ) :
    (b.sub a).val x v z d * a.val x v z d = b.val x v z d := by
  rw [← Deg.val_add]; congr 1
  obtain ⟨hx,hv,hz,hd⟩ := h
  ext <;> simp [Deg.add,Deg.sub] <;> omega

/-- Rational constants and the chart substitutions are the only divisions in the circuit. -/
inductive Expr where
  | const (n : ℤ) (d : ℕ)
  | var (i : Fin 4)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | pow (a : Expr) (n : ℕ)
  deriving Inhabited

instance (n : ℕ) : OfNat Expr n := ⟨.const n 1⟩
instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Pow Expr ℕ := ⟨.pow⟩

noncomputable def Expr.val (x v z d : ℝ) : Expr → ℝ
  | .const n k => n / (max 1 k : ℕ)
  | .var i => ![x,v,z,d] i
  | .add a b => a.val x v z d + b.val x v z d
  | .mul a b => a.val x v z d * b.val x v z d
  | .neg a => -a.val x v z d
  | .pow a n => a.val x v z d ^ n

def ppow (a : P) : ℕ → P
  | 0 => ops.const 1
  | 1 => a
  | n+2 => ops.mul a (ppow a (n+1))

private theorem ppow_eval {x v z d : ℝ} (s : Sound ops (eval x v z d)) (a : P) (n : ℕ) :
    eval x v z d (ppow a n) = (eval x v z d a)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ppow,s.const]
  | one => simp [ppow]
  | more n h ih => rw [ppow,s.mul,ih,pow_succ]; ring

def lift1 (axis : P) (deg : ℕ) (p : P) : P :=
  if deg = 0 then p else ops.mul (ppow (ops.add (ops.const 1) axis) deg) p
def liftTo (a : Deg) (p : P) : P := lift1 D a.d (lift1 Z a.z (lift1 V a.v (lift1 X a.x p)))
private theorem lift1_eval {x v z d : ℝ} (s : Sound ops (eval x v z d)) (axis : P) (n : ℕ) (p : P) :
    eval x v z d (lift1 axis n p) = (1 + eval x v z d axis)^n * eval x v z d p := by
  unfold lift1; split <;> rename_i h
  · simp [h]
  · simp [s.mul,ppow_eval s,s.add,s.const]
theorem lift_eval {x v z d : ℝ} (s : Sound ops (eval x v z d)) (a : Deg) (p : P) :
    eval x v z d (liftTo a p) = a.val x v z d * eval x v z d p := by
  simp only [liftTo,lift1_eval s,eval_X,eval_V,eval_Z,eval_D,Deg.val]; ring

structure Fr where
  n : P
  k : ℕ+
  deg : Deg

def scaleP (k : ℕ) (p : P) := if k=1 then p else ops.mul (ops.const k) p
theorem scale_eval' {x v z d : ℝ} (s : Sound ops (eval x v z d)) (k : ℕ) (p : P) :
    eval x v z d (scaleP k p) = k*eval x v z d p := by
  unfold scaleP; split <;> simp_all [s.mul,s.const]

def Fr.add (a b : Fr) : Fr :=
  let m := a.deg.max b.deg
  let na := liftTo (m.sub a.deg) a.n
  let nb := liftTo (m.sub b.deg) b.n
  let k := Nat.lcm a.k b.k
  ⟨ops.add (scaleP (k/a.k) na) (scaleP (k/b.k) nb),⟨k,Nat.lcm_pos a.k.pos b.k.pos⟩,m⟩
def Fr.mul (a b : Fr) : Fr := ⟨ops.mul a.n b.n,a.k*b.k,a.deg.add b.deg⟩
def Fr.neg (a : Fr) : Fr := ⟨ops.mul (ops.const (-1)) a.n,a.k,a.deg⟩
def Fr.one : Fr := ⟨ops.const 1,1,{}⟩
def Fr.pow (a : Fr) : ℕ → Fr
  | 0 => Fr.one
  | 1 => a
  | n+2 => a.mul (a.pow (n+1))

def Expr.compile : Expr → Fr
  | .const n k => ⟨ops.const n,⟨max 1 k,by omega⟩,{}⟩
  | .var 0 => ⟨X,1,{x:=1}⟩
  | .var 1 => ⟨V,1,{v:=1}⟩
  | .var 2 => ⟨Z,1,{z:=1}⟩
  | .var 3 => ⟨D,1,{d:=1}⟩
  | .add a b => a.compile.add b.compile
  | .mul a b => a.compile.mul b.compile
  | .neg a => a.compile.neg
  | .pow a n => a.compile.pow n

noncomputable def Fr.val (a : Fr) (x v z d : ℝ) :=
  eval x v z d a.n / ((a.k : ℕ) * a.deg.val x v z d)

section
variable {x v z d : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hz : 0 ≤ z) (hd : 0 ≤ d)
include hx hv hz hd
private theorem fr_add (a b : Fr) : (a.add b).val x v z d = a.val x v z d + b.val x v z d := by
  have s := sound hx hv hz hd
  have ha : a.deg.le (a.deg.max b.deg) := ⟨le_max_left ..,le_max_left ..,le_max_left ..,le_max_left ..⟩
  have hb : b.deg.le (a.deg.max b.deg) := ⟨le_max_right ..,le_max_right ..,le_max_right ..,le_max_right ..⟩
  have ea := Deg.val_lift ha x v z d
  have eb := Deg.val_lift hb x v z d
  have pa := (a.deg.val_pos hx hv hz hd).ne'
  have pb := (b.deg.val_pos hx hv hz hd).ne'
  have pm := ((a.deg.max b.deg).val_pos hx hv hz hd).ne'
  have ka : ((a.k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast a.k.ne_zero
  have kb : ((b.k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast b.k.ne_zero
  let k := Nat.lcm (a.k : ℕ) b.k
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos a.k.pos b.k.pos).ne'
  have la : ((k/a.k : ℕ):ℝ) * (a.k:ℕ) = k := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left (a.k : ℕ) b.k)
  have lb : ((k/b.k : ℕ):ℝ) * (b.k:ℕ) = k := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right (a.k : ℕ) (b.k:ℕ))
  change eval _ _ _ _ (ops.add _ _) / ((k : ℝ) * (a.deg.max b.deg).val x v z d) = _
  rw [s.add,scale_eval' s,scale_eval' s,lift_eval s,lift_eval s]
  change ((((k/a.k : ℕ):ℝ) * _ + ((k/b.k : ℕ):ℝ) * _) / _) = _
  unfold Fr.val
  field_simp
  linear_combination ((k/a.k : ℕ) * eval x v z d a.n * (a.k : ℕ) * (b.k : ℕ) * b.deg.val x v z d)*ea + ((k/b.k : ℕ) * eval x v z d b.n * (a.k : ℕ) * (b.k : ℕ) * a.deg.val x v z d)*eb + (eval x v z d a.n * (b.k : ℕ) * b.deg.val x v z d * (a.deg.max b.deg).val x v z d)*la + (eval x v z d b.n * (a.k : ℕ) * a.deg.val x v z d * (a.deg.max b.deg).val x v z d)*lb
private theorem fr_mul (a b : Fr) : (a.mul b).val x v z d = a.val x v z d * b.val x v z d := by
  have s := sound hx hv hz hd
  simp only [Fr.mul,Fr.val,s.mul,PNat.mul_coe,Nat.cast_mul,Deg.val_add]; ring
private theorem fr_neg (a : Fr) : a.neg.val x v z d = -a.val x v z d := by
  have s := sound hx hv hz hd
  simp [Fr.neg,Fr.val,s.mul,s.const,neg_div]
private theorem fr_pow (a : Fr) (n : ℕ) : (a.pow n).val x v z d = (a.val x v z d)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Fr.pow,Fr.one,Fr.val,Deg.val,(sound hx hv hz hd).const]
  | one => simp [Fr.pow]
  | more n _ ih => rw [Fr.pow,fr_mul hx hv hz hd,ih,pow_succ]; ring

theorem compile_eval (a : Expr) : a.compile.val x v z d = a.val (x/(1+x)) (v/(1+v)) (z/(1+z)) (d/(1+d)) := by
  induction a with
  | const n k => simp [Expr.compile,Fr.val,Expr.val,Deg.val,(sound hx hv hz hd).const]
  | var i => fin_cases i <;> simp [Expr.compile,Fr.val,Expr.val,Deg.val]
  | add a b e f => rw [Expr.compile,fr_add hx hv hz hd,e,f,Expr.val]
  | mul a b e f => rw [Expr.compile,fr_mul hx hv hz hd,e,f,Expr.val]
  | neg a e => rw [Expr.compile,fr_neg hx hv hz hd,e,Expr.val]
  | pow a n e => rw [Expr.compile,fr_pow hx hv hz hd,e,Expr.val]
end
end MMSFormal.Certificates.SignPolynomial
