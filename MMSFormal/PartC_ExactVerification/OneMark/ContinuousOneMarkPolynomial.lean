import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightDraws
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentEightShapes

/-! Integer polynomial for the degree-eight one-mark bound on continuous density bands. -/

namespace MMSFormal.OneMark.Continuous
open Finset MomentEight TwoMark.Archive
variable {R : Type*} [CommRing R]

def shapes (l : ℕ) :=
  (momentTable l).filter (fun e => e.1.all (fun i => decide (2 ≤ i)))

def headNum (j : ℕ) (b : Bool) (p u : R) : R :=
  p^j * ∏ i ∈ range j, (1 - ((i+(if b then 1 else 0):ℕ):R)*u)

def tailDen (j : ℕ) (p u : R) : R :=
  ∏ i ∈ range (8-j), (1 - ((j+i+1:ℕ):R)*p*u)

def weightNum (terms : List (ℕ × ℤ)) (b : Bool) (p u : R) : R :=
  (terms.map (fun e => (e.2:R) * headNum e.1 b p u * tailDen e.1 p u)).sum

def shiftNum (cs : List ℤ) (l t : ℕ) (x W : R) : R :=
  ∑ i ∈ range cs.length, if l ≤ i then
    ((cs.getD i 0 : ℤ):R) * (i.choose l:R) * x^(i-l) * W^(8-t-(i-l)) else 0

def symNum (sh : List ℕ) (z w : R) : R :=
  let g := drawPowers sh
  let i := g.getD 0 0
  let j := g.getD 1 0
  z^i*w^j+w^i*z^j

def pieceWith (cs : List ℤ) (b : Bool) (p u y : R) (draw : List ℕ → R) (l : ℕ)
    (e : List ℕ × List (ℕ × ℤ)) : R :=
  let A := p*(1-p)
  let W := 1-p*u
  let x := (if b then 1-p else -p)*y
  let t := e.1.length
  shiftNum cs l t x W * A^(4-t) * (W^2-A*y^2)^t * draw e.1 *
    weightNum e.2 b p u

def branchWith (cs : List ℤ) (b : Bool) (p u y : R) (draw : List ℕ → R) : R :=
  ∑ l ∈ range cs.length, ((shapes l).map (pieceWith cs b p u y draw l)).sum

def denominator (p u : R) : R :=
  2*(p*(1-p))^4*(1-p*u)^8*tailDen 0 p u

def functionPart (cs : Bool → List ℤ) (scale : ℤ) (p u y : R) (draw : List ℕ → R) : R :=
  (1-p)*branchWith (cs false) false p u y draw +
  p*branchWith (cs true) true p u y draw - denominator p u*p*(scale:R)

def cleared (cs : Bool → List ℤ) (scale : ℤ) (p u y z w : R) : R :=
  functionPart cs scale p u y (fun sh => symNum sh z w)

variable {S : Type*} [CommRing S]

theorem map_functionPart (f : R →+* S) (cs : Bool → List ℤ) (scale : ℤ) (p u y : R)
    (draw : List ℕ → R) :
    f (functionPart cs scale p u y draw) =
    functionPart cs scale (f p) (f u) (f y) (fun sh => f (draw sh)) := by
  have piece_map (c : List ℤ) (b : Bool) (l : ℕ) (e : List ℕ × List (ℕ × ℤ)) :
      f (pieceWith c b p u y draw l e) =
      pieceWith c b (f p) (f u) (f y) (fun sh => f (draw sh)) l e := by
    cases b <;>
      simp [pieceWith,shiftNum,weightNum,headNum,tailDen,map_list_sum,
        apply_ite f,List.map_map,Function.comp_def]
  simp [functionPart,denominator,tailDen,branchWith,map_list_sum,List.map_map,Function.comp_def,
    piece_map,map_ofNat]

theorem map_cleared (f : R →+* S) (cs : Bool → List ℤ) (scale : ℤ) (p u y z w : R) :
    f (cleared cs scale p u y z w) = cleared cs scale (f p) (f u) (f y) (f z) (f w) := by
  simp [cleared,map_functionPart,symNum]

end MMSFormal.OneMark.Continuous
