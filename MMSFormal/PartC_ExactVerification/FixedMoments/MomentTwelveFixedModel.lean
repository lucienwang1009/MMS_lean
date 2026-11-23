import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveProbability
import MMSFormal.PartC_ExactVerification.Bernstein.MomentTwelveBernstein
import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive
import Mathlib.Data.List.GetD

namespace MMSFormal.MomentTwelve.Fixed
open Finset MMS.Sampling TwoMark.Archive

/-- Each summand has one marked-coordinate power and a symmetrized product of
four powers of residual coordinates; a short exponent list is padded by zeros. -/
structure Atom where
  head : ℕ
  draws : List ℕ
  coeff : ℚ

noncomputable def evalTerms (ts : List Atom) (x : ℝ) (Y : List ℕ → ℝ) : ℝ :=
  (ts.map fun t => (t.coeff:ℝ)*x^t.head*Y t.draws).sum

noncomputable def sym (z : Fin 4 → ℝ) (g : List ℕ) : ℝ :=
  symPower4 (fun i => g.getD i 0) z

def atomBlock (l r : ℕ) (e : List ℕ × ℚ) (co : ℤ) (slope Q delta : ℚ) : List Atom :=
  if l ≤ r then (List.range (e.1.length+1)).map fun t =>
    ⟨r-l+2*t, drawPowers e.1,
      co * (r.choose l:ℚ) * slope^(r-l) * e.2 * (e.1.length.choose t:ℚ) *
      delta^t * Q^(e.1.length-t)⟩
  else []

def branchTerms (m s : ℕ) (cs : List ℤ) (slope Q delta : ℚ) : List Atom :=
  (List.range cs.length).flatMap fun l => (shapeTerms m s l).flatMap fun e =>
    (List.range cs.length).flatMap fun r => atomBlock l r e (cs.getD r 0) slope Q delta

private theorem eval_flat {β : Type} (ls : List β) (f : β → List Atom) (x : ℝ) (Y : List ℕ → ℝ) :
    evalTerms (ls.flatMap f) x Y = (ls.map fun v => evalTerms (f v) x Y).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,evalTerms,List.map_append,List.sum_append] at ih ⊢
    rw [ih]

private theorem range_map_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

private theorem eval_block (l r : ℕ) (e : List ℕ × ℚ) (co : ℤ) (slope Q delta : ℚ)
    (x : ℝ) (Y : List ℕ → ℝ) :
    evalTerms (atomBlock l r e co slope Q delta) x Y =
      (if l ≤ r then (co:ℝ)*(r.choose l:ℝ)*((slope:ℝ)*x)^(r-l) else 0) *
        ((e.2:ℝ) * ((Q:ℝ)+(delta:ℝ)*x^2)^e.1.length * Y (drawPowers e.1)) := by
  by_cases h : l ≤ r
  · simp only [atomBlock,h,if_true,evalTerms,List.map_map,Function.comp_def]
    rw [range_map_sum]
    push_cast
    rw [show (Q:ℝ)+(delta:ℝ)*x^2 = (delta:ℝ)*x^2+Q by ring,add_pow]
    rw [mul_sum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [pow_add,mul_pow,pow_mul]
    ring
  · simp [atomBlock,h,evalTerms]

theorem branch_semantics (m s : ℕ) (cs : List ℤ) (slope Q delta : ℚ) (x : ℝ) (z : Fin 4 → ℝ) :
    evalTerms (branchTerms m s cs slope Q delta) x (sym z) =
      polyKernel m s cs ((slope:ℝ)*x) ((Q:ℝ)+(delta:ℝ)*x^2) z := by
  unfold branchTerms polyKernel
  rw [eval_flat,range_map_sum]
  apply sum_congr rfl
  intro l hl
  rw [eval_flat]
  generalize he : shapeTerms m s l = ts
  clear he
  induction ts with
  | nil => simp
  | cons e ts ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [ih,eval_flat,range_map_sum]
    simp_rw [eval_block]
    rw [←sum_mul]
    simp only [add_left_inj,shiftCoeff,drawKernel,Pi.smul_apply,smul_eq_mul,sym]
    ring

def scaleTerms (a : ℚ) (ts : List Atom) :=
  ts.map fun t => {t with coeff := a*t.coeff}

theorem eval_scale (a : ℚ) (ts : List Atom) (x : ℝ) (Y : List ℕ → ℝ) :
    evalTerms (scaleTerms a ts) x Y = (a:ℝ)*evalTerms ts x Y := by
  simp only [evalTerms, scaleTerms, List.map_map, Function.comp_def, Rat.cast_mul]
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  ring

end MMSFormal.MomentTwelve.Fixed
