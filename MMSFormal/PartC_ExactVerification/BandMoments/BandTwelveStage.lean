import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveMarkedControl
import Lean.Elab.Term

namespace MMSFormal.MomentTwelve.Band
open OneMark.Continuous Certificates.SignPolynomial
open private commonDen anchor makeSide Side.ready from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLinear

def smallTerms (ts : List BasisTerm) := ts.map fun t => t.2.scalar 1 1 1 1 true

def sharedMarker (b : Linear.Bounds) (ts : List BasisTerm) : Expr :=
  anchor b (commonDen (smallTerms ts))

def signedTerm (b : Linear.Bounds) (m : Expr) (t : BasisTerm) : FrScalar :=
  FrScalar.add b.x b.v b.z b.base (t.2.scalar b.x b.v b.z b.base false)
    (m.scalar b.x b.v b.z b.base false)

def stage (r : Archive.BandRow) (i : ℕ) : List FrScalar :=
  let ts := markChart r
  let m := sharedMarker markBounds ts
  (((ts.drop (4*i)).take 4).map (signedTerm markBounds m))

theorem stage_flatten (r : Archive.BandRow) (n : ℕ) (h : (markChart r).length ≤ 4*n) :
    ((List.range n).flatMap (stage r)) =
      (Linear.prepare markBounds ((markChart r).map Prod.snd)).signed.terms := by
  let ts := markChart r
  let b := markBounds
  let f := signedTerm b (sharedMarker b ts)
  have chunks (j : ℕ) :
      ((List.range j).flatMap (stage r)) = (ts.take (4*j)).map f := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
      change _ ++ (((ts.drop (4*j)).take 4).map f) = _
      rw [←List.map_append,←List.take_add]
      simp [Nat.mul_succ]
  rw [chunks,List.take_of_length_le h]
  simp [Linear.prepare,makeSide,ts,f,b,sharedMarker,smallTerms,signedTerm,List.map_map,Function.comp_def]

def packStaged (b : Linear.Bounds) (ts : List BasisTerm) (g : DrawGrid) (ss : List FrScalar) : Packed :=
  let small := smallTerms ts
  let marker := sharedMarker b ts
  let a := makeSide 1 1 1 1 true marker small
  let s : Linear.Side := ⟨marker.scalar b.x b.v b.z b.base false,ss⟩
  let deg := a.zero.deg
  ⟨b.bits,b.nx*b.nv*b.nz*b.nd,
    Side.ready a && Side.ready s && decide
      (deg.x+1 ≤ b.nx ∧ deg.v+1 ≤ b.nv ∧ deg.z+1 ≤ b.nz ∧ deg.d+1 ≤ b.nd),
    g,bank ts a.terms,bank ts s.terms⟩

theorem pack_staged_eq (b : Linear.Bounds) (ts : List BasisTerm) (g : DrawGrid)
    (ss : List FrScalar) (hs : ss = (Linear.prepare b (ts.map Prod.snd)).signed.terms) :
    packStaged b ts g ss = pack b ts g := by
  subst ss
  simp [packStaged,smallTerms,sharedMarker,Linear.prepare,pack,makeSide,List.map_map,Function.comp_def]

deriving instance Lean.ToExpr for Deg
deriving instance DecidableEq for FrScalar
open Lean Elab Term in
elab "scalar_stage% " t:term : term => do
  let xs ← unsafe evalTerm (List FrScalar) (mkApp (mkConst ``List [.zero]) (mkConst ``FrScalar)) t
  let elems := xs.map (fun x => mkApp3 (mkConst ``FrScalar.mk) (toExpr x.n)
    (mkApp (mkConst ``Nat.succPNat) (toExpr (x.k.val-1))) (toExpr x.deg))
  return ← Meta.mkListLit (mkConst ``FrScalar) elems

def state (r : Archive.BandRow) :=
  let b := markBounds
  (sharedMarker b (markChart r)).scalar b.x b.v b.z b.base false

def stageAt (r : Archive.BandRow) (z : FrScalar) (i : ℕ) :=
  let b := markBounds
  (((markChart r).drop (4*i)).take 4).map fun t =>
    FrScalar.add b.x b.v b.z b.base (t.2.scalar b.x b.v b.z b.base false) z

theorem stage_at_eq (r : Archive.BandRow) (z : FrScalar) (h : z=state r) (i : ℕ) :
    stageAt r z i = stage r i := by subst z; rfl

open Lean Elab Term in
elab "scalar_state% " t:term : term => do
  let x ← unsafe evalTerm FrScalar (mkConst ``FrScalar) t
  return mkApp3 (mkConst ``FrScalar.mk) (toExpr x.n)
    (mkApp (mkConst ``Nat.succPNat) (toExpr (x.k.val-1))) (toExpr x.deg)

open Lean Elab Term in
/-- The stage literals are proof-only definitions. Inline just those literals
for the temporary evaluator; it need not generate any executable stage code. -/
elab "packed_stages% " t:term " using " ss:ident : term => do
  let ty := Lean.mkConst ``Packed
  let arg ← elabTerm t (some ty)
  let xs ← elabTerm ss none
  synthesizeSyntheticMVarsNoPostponing
  let arg ← instantiateMVars arg
  let some n := xs.consumeMData.constName? | throwError "expected the stage table"
  let env ← getEnv
  let some rhs := (env.find? n).bind (·.value?) | throwError "missing stage table"
  let tList := mkApp (mkConst ``List [.zero]) (mkConst ``FrScalar)
  let rows := rhs.replace fun e => do
    let c ← e.constName?
    let info ← env.find? c
    if info.type == tList then info.value? else none
  let expanded := arg.replace fun e => if e.isConstOf n then some rows else none
  let p ← unsafe Meta.evalExpr Packed ty expanded
  return toExpr p

private theorem gather (f : ℕ → List FrScalar) : (List.range 39).flatMap f =
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38].flatten := by rfl

/-- Reduce each group of four signed coefficient evaluations in its own kernel
declaration. The resulting cache has the same specification as `markedPack`. -/
macro "build_mark_cache " r:ident " as " out:ident " with " eqn:ident : command =>
  `(section
    private def z : FrScalar := scalar_state% state $r
    private theorem hz : z = state $r := by decide +kernel
    private noncomputable def s0 : List FrScalar := scalar_stage% stageAt $r z 0
    private theorem h0 : s0 = stage $r 0 := Eq.trans (by decide +kernel : _ = stageAt $r z 0) (stage_at_eq $r z hz 0)
    private noncomputable def s1 : List FrScalar := scalar_stage% stageAt $r z 1
    private theorem h1 : s1 = stage $r 1 := Eq.trans (by decide +kernel : _ = stageAt $r z 1) (stage_at_eq $r z hz 1)
    private noncomputable def s2 : List FrScalar := scalar_stage% stageAt $r z 2
    private theorem h2 : s2 = stage $r 2 := Eq.trans (by decide +kernel : _ = stageAt $r z 2) (stage_at_eq $r z hz 2)
    private noncomputable def s3 : List FrScalar := scalar_stage% stageAt $r z 3
    private theorem h3 : s3 = stage $r 3 := Eq.trans (by decide +kernel : _ = stageAt $r z 3) (stage_at_eq $r z hz 3)
    private noncomputable def s4 : List FrScalar := scalar_stage% stageAt $r z 4
    private theorem h4 : s4 = stage $r 4 := Eq.trans (by decide +kernel : _ = stageAt $r z 4) (stage_at_eq $r z hz 4)
    private noncomputable def s5 : List FrScalar := scalar_stage% stageAt $r z 5
    private theorem h5 : s5 = stage $r 5 := Eq.trans (by decide +kernel : _ = stageAt $r z 5) (stage_at_eq $r z hz 5)
    private noncomputable def s6 : List FrScalar := scalar_stage% stageAt $r z 6
    private theorem h6 : s6 = stage $r 6 := Eq.trans (by decide +kernel : _ = stageAt $r z 6) (stage_at_eq $r z hz 6)
    private noncomputable def s7 : List FrScalar := scalar_stage% stageAt $r z 7
    private theorem h7 : s7 = stage $r 7 := Eq.trans (by decide +kernel : _ = stageAt $r z 7) (stage_at_eq $r z hz 7)
    private noncomputable def s8 : List FrScalar := scalar_stage% stageAt $r z 8
    private theorem h8 : s8 = stage $r 8 := Eq.trans (by decide +kernel : _ = stageAt $r z 8) (stage_at_eq $r z hz 8)
    private noncomputable def s9 : List FrScalar := scalar_stage% stageAt $r z 9
    private theorem h9 : s9 = stage $r 9 := Eq.trans (by decide +kernel : _ = stageAt $r z 9) (stage_at_eq $r z hz 9)
    private noncomputable def s10 : List FrScalar := scalar_stage% stageAt $r z 10
    private theorem h10 : s10 = stage $r 10 := Eq.trans (by decide +kernel : _ = stageAt $r z 10) (stage_at_eq $r z hz 10)
    private noncomputable def s11 : List FrScalar := scalar_stage% stageAt $r z 11
    private theorem h11 : s11 = stage $r 11 := Eq.trans (by decide +kernel : _ = stageAt $r z 11) (stage_at_eq $r z hz 11)
    private noncomputable def s12 : List FrScalar := scalar_stage% stageAt $r z 12
    private theorem h12 : s12 = stage $r 12 := Eq.trans (by decide +kernel : _ = stageAt $r z 12) (stage_at_eq $r z hz 12)
    private noncomputable def s13 : List FrScalar := scalar_stage% stageAt $r z 13
    private theorem h13 : s13 = stage $r 13 := Eq.trans (by decide +kernel : _ = stageAt $r z 13) (stage_at_eq $r z hz 13)
    private noncomputable def s14 : List FrScalar := scalar_stage% stageAt $r z 14
    private theorem h14 : s14 = stage $r 14 := Eq.trans (by decide +kernel : _ = stageAt $r z 14) (stage_at_eq $r z hz 14)
    private noncomputable def s15 : List FrScalar := scalar_stage% stageAt $r z 15
    private theorem h15 : s15 = stage $r 15 := Eq.trans (by decide +kernel : _ = stageAt $r z 15) (stage_at_eq $r z hz 15)
    private noncomputable def s16 : List FrScalar := scalar_stage% stageAt $r z 16
    private theorem h16 : s16 = stage $r 16 := Eq.trans (by decide +kernel : _ = stageAt $r z 16) (stage_at_eq $r z hz 16)
    private noncomputable def s17 : List FrScalar := scalar_stage% stageAt $r z 17
    private theorem h17 : s17 = stage $r 17 := Eq.trans (by decide +kernel : _ = stageAt $r z 17) (stage_at_eq $r z hz 17)
    private noncomputable def s18 : List FrScalar := scalar_stage% stageAt $r z 18
    private theorem h18 : s18 = stage $r 18 := Eq.trans (by decide +kernel : _ = stageAt $r z 18) (stage_at_eq $r z hz 18)
    private noncomputable def s19 : List FrScalar := scalar_stage% stageAt $r z 19
    private theorem h19 : s19 = stage $r 19 := Eq.trans (by decide +kernel : _ = stageAt $r z 19) (stage_at_eq $r z hz 19)
    private noncomputable def s20 : List FrScalar := scalar_stage% stageAt $r z 20
    private theorem h20 : s20 = stage $r 20 := Eq.trans (by decide +kernel : _ = stageAt $r z 20) (stage_at_eq $r z hz 20)
    private noncomputable def s21 : List FrScalar := scalar_stage% stageAt $r z 21
    private theorem h21 : s21 = stage $r 21 := Eq.trans (by decide +kernel : _ = stageAt $r z 21) (stage_at_eq $r z hz 21)
    private noncomputable def s22 : List FrScalar := scalar_stage% stageAt $r z 22
    private theorem h22 : s22 = stage $r 22 := Eq.trans (by decide +kernel : _ = stageAt $r z 22) (stage_at_eq $r z hz 22)
    private noncomputable def s23 : List FrScalar := scalar_stage% stageAt $r z 23
    private theorem h23 : s23 = stage $r 23 := Eq.trans (by decide +kernel : _ = stageAt $r z 23) (stage_at_eq $r z hz 23)
    private noncomputable def s24 : List FrScalar := scalar_stage% stageAt $r z 24
    private theorem h24 : s24 = stage $r 24 := Eq.trans (by decide +kernel : _ = stageAt $r z 24) (stage_at_eq $r z hz 24)
    private noncomputable def s25 : List FrScalar := scalar_stage% stageAt $r z 25
    private theorem h25 : s25 = stage $r 25 := Eq.trans (by decide +kernel : _ = stageAt $r z 25) (stage_at_eq $r z hz 25)
    private noncomputable def s26 : List FrScalar := scalar_stage% stageAt $r z 26
    private theorem h26 : s26 = stage $r 26 := Eq.trans (by decide +kernel : _ = stageAt $r z 26) (stage_at_eq $r z hz 26)
    private noncomputable def s27 : List FrScalar := scalar_stage% stageAt $r z 27
    private theorem h27 : s27 = stage $r 27 := Eq.trans (by decide +kernel : _ = stageAt $r z 27) (stage_at_eq $r z hz 27)
    private noncomputable def s28 : List FrScalar := scalar_stage% stageAt $r z 28
    private theorem h28 : s28 = stage $r 28 := Eq.trans (by decide +kernel : _ = stageAt $r z 28) (stage_at_eq $r z hz 28)
    private noncomputable def s29 : List FrScalar := scalar_stage% stageAt $r z 29
    private theorem h29 : s29 = stage $r 29 := Eq.trans (by decide +kernel : _ = stageAt $r z 29) (stage_at_eq $r z hz 29)
    private noncomputable def s30 : List FrScalar := scalar_stage% stageAt $r z 30
    private theorem h30 : s30 = stage $r 30 := Eq.trans (by decide +kernel : _ = stageAt $r z 30) (stage_at_eq $r z hz 30)
    private noncomputable def s31 : List FrScalar := scalar_stage% stageAt $r z 31
    private theorem h31 : s31 = stage $r 31 := Eq.trans (by decide +kernel : _ = stageAt $r z 31) (stage_at_eq $r z hz 31)
    private noncomputable def s32 : List FrScalar := scalar_stage% stageAt $r z 32
    private theorem h32 : s32 = stage $r 32 := Eq.trans (by decide +kernel : _ = stageAt $r z 32) (stage_at_eq $r z hz 32)
    private noncomputable def s33 : List FrScalar := scalar_stage% stageAt $r z 33
    private theorem h33 : s33 = stage $r 33 := Eq.trans (by decide +kernel : _ = stageAt $r z 33) (stage_at_eq $r z hz 33)
    private noncomputable def s34 : List FrScalar := scalar_stage% stageAt $r z 34
    private theorem h34 : s34 = stage $r 34 := Eq.trans (by decide +kernel : _ = stageAt $r z 34) (stage_at_eq $r z hz 34)
    private noncomputable def s35 : List FrScalar := scalar_stage% stageAt $r z 35
    private theorem h35 : s35 = stage $r 35 := Eq.trans (by decide +kernel : _ = stageAt $r z 35) (stage_at_eq $r z hz 35)
    private noncomputable def s36 : List FrScalar := scalar_stage% stageAt $r z 36
    private theorem h36 : s36 = stage $r 36 := Eq.trans (by decide +kernel : _ = stageAt $r z 36) (stage_at_eq $r z hz 36)
    private noncomputable def s37 : List FrScalar := scalar_stage% stageAt $r z 37
    private theorem h37 : s37 = stage $r 37 := Eq.trans (by decide +kernel : _ = stageAt $r z 37) (stage_at_eq $r z hz 37)
    private noncomputable def s38 : List FrScalar := scalar_stage% stageAt $r z 38
    private theorem h38 : s38 = stage $r 38 := Eq.trans (by decide +kernel : _ = stageAt $r z 38) (stage_at_eq $r z hz 38)
    private noncomputable def ss : List FrScalar := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38].flatten
    private noncomputable def $out : Packed := packed_stages% packStaged markBounds (markChart $r) (drawGrid ($r).lo ($r).hi) ss using ss
    private theorem $eqn : $out = markedPack $r := by
      refine Eq.trans ?_ (pack_staged_eq markBounds (markChart $r) (drawGrid ($r).lo ($r).hi) ss ?_)
      · decide +kernel
      · rw [←stage_flatten $r 39 (by decide),gather]
        apply congrArg List.flatten
        simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38]
  end)

end MMSFormal.MomentTwelve.Band
