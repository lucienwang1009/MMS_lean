import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPolynomial

namespace MMSFormal.Certificates.SignPolynomial

def zhorner (e : α → ℤ) (v : ℤ) : List α → ℤ
  | [] => 0
  | x::xs => e x + v*zhorner e v xs

def evalZ (x v z d : ℤ) (p : P) : ℤ :=
  zhorner (zhorner (zhorner (zhorner id d) z) v) x p

def weight (f : α → ℕ) (xs : List α) : ℕ := (xs.map f).sum

def absSum (p : P) : ℕ := weight (weight (weight (weight Int.natAbs))) p

def Fits (p : P) (nx nv nz nd : ℕ) : Prop :=
  p.length ≤ nx ∧ ∀ l ∈ p, l.length ≤ nv ∧
    ∀ j ∈ l, j.length ≤ nz ∧ ∀ k ∈ j, k.length ≤ nd

/-- Set the sign bit in every lane, using one geometric-series division. -/
def signMask (bits n : ℕ) : ℕ :=
  2^bits * ((2^((bits+1)*n)-1)/(2^(bits+1)-1))

def maskOK (bits n : ℕ) (value : ℤ) : Bool :=
  let mask := signMask bits n
  ((value+mask).toNat &&& mask) == mask

end MMSFormal.Certificates.SignPolynomial
