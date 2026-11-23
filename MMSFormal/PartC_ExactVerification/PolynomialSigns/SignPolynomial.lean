import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite arrays of coefficients are represented in increasing degree.  The
four levels of Horner evaluation encode orthant polynomials on the chart. -/
namespace MMSFormal.Certificates.SignPolynomial

structure Ops (α : Type) where
  zero : α
  const : ℤ → α
  add : α → α → α
  mul : α → α → α
  pos : α → Bool

structure Sound {α : Type} (o : Ops α) (e : α → ℝ) : Prop where
  zero : e o.zero = 0
  const : ∀ z, e (o.const z) = z
  add : ∀ a b, e (o.add a b) = e a + e b
  mul : ∀ a b, e (o.mul a b) = e a * e b
  pos : ∀ a, o.pos a = true → 0 ≤ e a

def plus (f : α → α → α) : List α → List α → List α
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => f x y :: plus f xs ys

def times (o : Ops α) (ys : List α) : List α → List α
  | [] => []
  | [x] => ys.map (o.mul x)
  | x::y::xs => plus o.add (ys.map (o.mul x)) (o.zero :: times o ys (y::xs))

def lists (o : Ops α) : Ops (List α) :=
  ⟨[], fun n => [o.const n], plus o.add, fun xs ys => times o ys xs, fun xs => xs.all o.pos⟩

def horner (e : α → ℝ) (v : ℝ) : List α → ℝ
  | [] => 0
  | x::xs => e x + v*horner e v xs

private theorem plus_eval {o : Ops α} {e : α → ℝ} (s : Sound o e) (v : ℝ)
    (xs ys : List α) : horner e v (plus o.add xs ys) = horner e v xs + horner e v ys := by
  induction xs generalizing ys with
  | nil => simp [plus,horner]
  | cons x xs ih => cases ys with
    | nil => simp [plus,horner]
    | cons y ys => simp only [plus,horner,s.add,ih]; ring

private theorem scale_eval {o : Ops α} {e : α → ℝ} (s : Sound o e) (v : ℝ)
    (x : α) (ys : List α) : horner e v (ys.map (o.mul x)) = e x * horner e v ys := by
  induction ys with
  | nil => simp [horner]
  | cons y ys ih => simp only [List.map_cons,horner,s.mul,ih]; ring

private theorem times_eval {o : Ops α} {e : α → ℝ} (s : Sound o e) (v : ℝ)
    (xs ys : List α) : horner e v (times o ys xs) = horner e v xs * horner e v ys := by
  induction xs with
  | nil => simp [times,horner]
  | cons x xs ih =>
    cases xs with
    | nil => simp [times,scale_eval s,horner]
    | cons y ys => rw [times,plus_eval s,scale_eval s]; simp only [horner,s.zero,zero_add,ih]; ring

theorem list_sound {o : Ops α} {e : α → ℝ} (s : Sound o e) {v : ℝ} (hv : 0 ≤ v) :
    Sound (lists o) (horner e v) where
  zero := rfl
  const z := by simp [lists,horner,s.const]
  add := plus_eval s v
  mul := times_eval s v
  pos a h := by
    induction a with
    | nil => exact le_rfl
    | cons x xs ih =>
      change (x::xs).all o.pos = true at h
      simp only [List.all_cons,Bool.and_eq_true] at h
      obtain ⟨hx,hs⟩ := h
      exact add_nonneg (s.pos x hx) (mul_nonneg hv (ih hs))

def integers : Ops ℤ := ⟨0,id,(·+·),(·*·),fun z => decide (0 ≤ z)⟩

theorem int_sound : Sound integers (Int.cast : ℤ → ℝ) where
  zero := by simp [integers]
  const z := rfl
  add a b := Int.cast_add a b
  mul a b := Int.cast_mul a b
  pos a h := by exact_mod_cast (of_decide_eq_true h : 0 ≤ a)

abbrev P := List (List (List (List ℤ)))
def ops := lists (lists (lists (lists integers)))
def eval (x v z d : ℝ) := horner (horner (horner (horner (Int.cast : ℤ → ℝ) d) z) v) x

theorem sound {x v z d : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    Sound ops (eval x v z d) := list_sound (list_sound (list_sound (list_sound int_sound hd) hz) hv) hx

def X : P := [[],[[[1]]]]
def V : P := [[[],[[1]]]]
def Z : P := [[[[],[1]]]]
def D : P := [[[[0,1]]]]

@[simp] theorem eval_X (x v z d : ℝ) : eval x v z d X = x := by simp [eval,X,horner]
@[simp] theorem eval_V (x v z d : ℝ) : eval x v z d V = v := by simp [eval,V,horner]
@[simp] theorem eval_Z (x v z d : ℝ) : eval x v z d Z = z := by simp [eval,Z,horner]
@[simp] theorem eval_D (x v z d : ℝ) : eval x v z d D = d := by simp [eval,D,horner]
end MMSFormal.Certificates.SignPolynomial
