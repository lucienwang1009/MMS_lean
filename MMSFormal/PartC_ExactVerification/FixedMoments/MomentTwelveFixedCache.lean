import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedNormalized
import Lean.Elab.Term

namespace MMSFormal.MomentTwelve.Fixed
open Archive OneMark.Continuous.Linear Certificates.SignPolynomial
open OneMark.Continuous (scaledWeight)
open private dot weighted Side.ready from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLinear

structure UnitCache where
  bits : ℕ
  slots : ℕ
  ready : Bool
  abs : List ℤ
  signed : List ℤ
  deriving DecidableEq, Lean.ToExpr

private def compact (p : Prepared) : UnitCache :=
  let b := p.bounds
  let d := p.absolute.zero.deg
  ⟨b.bits, b.nx*b.nv*b.nz*b.nd, Side.ready p.absolute && Side.ready p.signed && decide
    (d.x+1 ≤ b.nx ∧ d.v+1 ≤ b.nv ∧ d.z+1 ≤ b.nz ∧ d.d+1 ≤ b.nd),
    p.absolute.terms.map FrScalar.n, p.signed.terms.map FrScalar.n⟩

private def dotInts (abs : Bool) : List ℤ → List ℤ → ℤ
  | a::as,w::ws => (if abs then (w.natAbs:ℤ) else w)*a + dotInts abs as ws
  | _,_ => 0

private theorem dot_correct (abs : Bool) (as : List FrScalar) (ws : List ℤ) :
    dotInts abs (as.map FrScalar.n) ws = dot abs as ws := by
  induction as generalizing ws with
  | nil => rfl
  | cons a as ih => cases ws with
    | nil => rfl
    | cons w ws => change _+dotInts _ _ _ = _+dot _ _ _; rw [ih]; rfl

private def UnitCache.test (c : UnitCache) (ws : List ℤ) : Bool :=
  c.ready && decide ((dotInts true c.abs ws).natAbs < 2^c.bits) &&
    maskOK c.bits c.slots (dotInts false c.signed ws)

private theorem compact_correct (p : Prepared) (ws : List ℤ) :
    (compact p).test ws = check p ws := by
  simp only [compact,UnitCache.test,check,dot_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  tauto

open Lean Elab Term in
elab "unit_cache% " t:term : term => do
  let v ← unsafe evalTerm UnitCache (mkConst ``UnitCache) t
  return toExpr v

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def cached : UnitCache := unit_cache% compact unitPrep

private theorem cache_eq : cached = compact unitPrep := by decide +kernel

noncomputable def cachedPass (r : FixedRow) : Bool := (List.finRange 13).all fun i =>
  let es := unitRow r i
  es.map Prod.fst == unitKeys && cached.test (es.map fun e => scaledWeight e.2 (commonDen es))

theorem cachedPass_sound (r : FixedRow) (hr : r ∈ fixedRows) (ok : cachedPass r = true) : ScoreBound r := by
  apply unitPass_sound _ hr
  simpa only [cachedPass,unitPass,cache_eq,compact_correct] using ok

end MMSFormal.MomentTwelve.Fixed
