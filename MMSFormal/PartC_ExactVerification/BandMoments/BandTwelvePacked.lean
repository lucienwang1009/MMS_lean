import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveDrawPlan
import Lean.Elab.Term

namespace MMSFormal.MomentTwelve.Band
open OneMark.Continuous Certificates.SignPolynomial Bernstein
open private dot weighted Side.ready from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLinear

abbrev Key := Option (Quad ℕ)
abbrev Program := Option (List (Quad ℕ × ℤ))

def key (t : BasisTerm) : Key :=
  t.1.map (fun s => (exponents s 0,exponents s 1,exponents s 2,exponents s 3))
def compileKey (a : Key) : Program := a.map fun v => plan ![v.1,v.2.1,v.2.2.1,v.2.2.2]
def runKey (g : DrawGrid) (q : DrawIndex) (u : Program) : ℤ := u.elim g.unit (applyPlan g q)

private theorem run_term (g : DrawGrid) (q : DrawIndex) (t : BasisTerm) :
    runKey g q (compileKey (key t)) = t.1.elim g.unit (fun sh => g.sym q (exponents sh)) := by
  rcases t with ⟨_ | s,e⟩
  · rfl
  · simp only [runKey,compileKey,key,Option.map_some,Option.elim,apply_plan]
    congr 1
    funext i
    fin_cases i <;> rfl

def updateKey (k : Key) (z : ℤ) : List (Key × ℤ) → List (Key × ℤ)
  | [] => [(k,z)]
  | (a,w)::ys => if k=a then (a,w+z)::ys else (a,w)::updateKey k z ys

def collectKeys : List BasisTerm → List FrScalar → List (Key × ℤ)
  | t::ts, e::es => updateKey (key t) e.n (collectKeys ts es)
  | _, _ => []

def bank (ts : List BasisTerm) (es : List FrScalar) :=
  (collectKeys ts es).map (fun e => (compileKey e.1,e.2))

private theorem updateSum (f : Key → ℤ) (k : Key) (z : ℤ) (ks : List (Key × ℤ)) :
    ((updateKey k z ks).map (fun p => f p.1*p.2)).sum = f k*z + (ks.map (fun p => f p.1*p.2)).sum := by
  induction ks with
  | nil => simp [updateKey]
  | cons e es ih =>
    rcases e with ⟨a,m⟩
    by_cases h : k=a
    · subst a; simp [updateKey,mul_add]; ring
    · simp [updateKey,h,ih]; ring

def bankSum (g : DrawGrid) (q : DrawIndex) (abs : Bool) (xs : List (Program × ℤ)) : ℤ :=
  (xs.map (fun x => (if abs then ((runKey g q x.1).natAbs:ℤ) else runKey g q x.1)*x.2)).sum

private theorem bank_correct (g : DrawGrid) (q : DrawIndex) (abs : Bool) (ts : List BasisTerm) (es : List FrScalar) :
    bankSum g q abs (bank ts es) = dot abs es (integerWeights g q ts) := by
  let f (k : Key) := if abs then ((runKey g q (compileKey k)).natAbs:ℤ) else runKey g q (compileKey k)
  change ((bank ts es).map (fun x => _)).sum = _
  simp only [bank,List.map_map,Function.comp_def]
  change ((collectKeys ts es).map (fun e => f e.1*e.2)).sum = _
  induction ts generalizing es with
  | nil => cases es <;> rfl
  | cons t ts ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      change ((updateKey (key t) e.n (collectKeys ts es)).map _).sum =
        weighted abs _ e.n + dot abs es (integerWeights g q ts)
      rw [updateSum,ih]
      simp only [f,run_term,weighted]

deriving instance DecidableEq, Lean.ToExpr for DrawGrid

set_option maxRecDepth 5000
set_option synthInstance.maxSize 256

instance programDec : DecidableEq Program := inferInstanceAs (DecidableEq (Option (List (Quad ℕ × ℤ))))

structure Packed where
  bits : ℕ
  slots : ℕ
  ready : Bool
  grid : DrawGrid
  absolute : List (Program × ℤ)
  signed : List (Program × ℤ)
  deriving DecidableEq, Lean.ToExpr

def pack (b : Linear.Bounds) (ts : List BasisTerm) (g : DrawGrid) : Packed :=
  let p := Linear.prepare b (ts.map Prod.snd)
  let deg := p.absolute.zero.deg
  ⟨b.bits,b.nx*b.nv*b.nz*b.nd,
    Side.ready p.absolute && Side.ready p.signed && decide
      (deg.x+1 ≤ b.nx ∧ deg.v+1 ≤ b.nv ∧ deg.z+1 ≤ b.nz ∧ deg.d+1 ≤ b.nd),
    g,bank ts p.absolute.terms,bank ts p.signed.terms⟩

def Packed.check (p : Packed) (q : DrawIndex) : Bool :=
  p.ready && decide ((bankSum p.grid q true p.absolute).natAbs < 2^p.bits) &&
    maskOK p.bits p.slots (bankSum p.grid q false p.signed)

theorem pack_correct (b : Linear.Bounds) (ts : List BasisTerm) (g : DrawGrid) (q : DrawIndex) :
    (pack b ts g).check q = Linear.check (Linear.prepare b (ts.map Prod.snd)) (integerWeights g q ts) := by
  simp only [pack,Packed.check,Linear.check,bank_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  tauto

def zeroPack (r : Archive.BandRow) := pack zeroBounds (zeroChart r) (drawGrid r.lo r.hi)

def Packed.group (p : Packed) (a : Fin 11) : Bool :=
  let ids := List.finRange 11
  ids.all fun b => b < a || ids.all (fun c => c < b || ids.all (fun d => d < c || p.check ![a,b,c,d]))

theorem groups_of_cache (r : Archive.BandRow) (p : Packed) (he : p=zeroPack r)
    (h : ∀ a, p.group a = true) : ∀ q, checkZero r q = true := by
  subst p
  intro q
  apply groups_sound r _ q
  intro a
  simpa only [Packed.group,zeroPack,pack_correct,group] using h a

open Lean Elab Term in
/-- Produce a literal cache. `pack_correct` is used only after a kernel proof
that this literal equals the original arithmetic expression. -/
elab "packed_cache% " t:term : term => do
  let p ← unsafe evalTerm Packed (mkConst ``Packed) t
  return toExpr p

end MMSFormal.MomentTwelve.Band
