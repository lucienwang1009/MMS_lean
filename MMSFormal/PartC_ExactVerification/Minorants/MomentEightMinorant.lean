import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightData

namespace MMSFormal.TwoMark.Archive

open MMSFormal.Certificates.LargeRoot

/-! Homogenize each degree-eight polynomial on a half-line. A leaf is valid
if every coefficient of its homogeneous polynomial is nonnegative. Bisecting
the positive quadrant in the coordinate u/(u+v) gives two new octics. -/

private structure Octic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ

private def parse : List ℤ → Option Octic
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8] => some ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
  | _ => none

private def Octic.coeffs (f : Octic) := [f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8]

private theorem parse_correct {cs f} (h : parse cs = some f) : cs = f.coeffs := by
  unfold parse at h
  split at h
  · cases h; rfl
  · contradiction

private def Octic.val (f : Octic) (u v : ℝ) : ℝ :=
  f.c0*v^8 +
    f.c1*u*v^7 +
    f.c2*u^2*v^6 +
    f.c3*u^3*v^5 +
    f.c4*u^4*v^4 +
    f.c5*u^5*v^3 +
    f.c6*u^6*v^2 +
    f.c7*u^7*v +
    f.c8*u^8

private def Octic.left (f : Octic) : Octic :=
  ⟨256*f.c0,
   128*(8*f.c0 + f.c1),
   64*(28*f.c0 + 7*f.c1 + f.c2),
   32*(56*f.c0 + 21*f.c1 + 6*f.c2 + f.c3),
   16*(70*f.c0 + 35*f.c1 + 15*f.c2 + 5*f.c3 + f.c4),
   8*(56*f.c0 + 35*f.c1 + 20*f.c2 + 10*f.c3 + 4*f.c4 + f.c5),
   4*(28*f.c0 + 21*f.c1 + 15*f.c2 + 10*f.c3 + 6*f.c4 + 3*f.c5 + f.c6),
   2*(8*f.c0 + 7*f.c1 + 6*f.c2 + 5*f.c3 + 4*f.c4 + 3*f.c5 + 2*f.c6 + f.c7),
   f.c0 + f.c1 + f.c2 + f.c3 + f.c4 + f.c5 + f.c6 + f.c7 + f.c8⟩

private def Octic.right (f : Octic) : Octic :=
  ⟨f.c0 + f.c1 + f.c2 + f.c3 + f.c4 + f.c5 + f.c6 + f.c7 + f.c8,
   2*(f.c1 + 2*f.c2 + 3*f.c3 + 4*f.c4 + 5*f.c5 + 6*f.c6 + 7*f.c7 + 8*f.c8),
   4*(f.c2 + 3*f.c3 + 6*f.c4 + 10*f.c5 + 15*f.c6 + 21*f.c7 + 28*f.c8),
   8*(f.c3 + 4*f.c4 + 10*f.c5 + 20*f.c6 + 35*f.c7 + 56*f.c8),
   16*(f.c4 + 5*f.c5 + 15*f.c6 + 35*f.c7 + 70*f.c8),
   32*(f.c5 + 6*f.c6 + 21*f.c7 + 56*f.c8),
   64*(f.c6 + 7*f.c7 + 28*f.c8),
   128*(f.c7 + 8*f.c8),
   256*f.c8⟩

private theorem left_val (f : Octic) (u v : ℝ) : f.left.val u v = f.val u (u+2*v) := by
  unfold Octic.left Octic.val
  push_cast
  ring

private theorem right_val (f : Octic) (u v : ℝ) : f.right.val u v = f.val (2*u+v) v := by
  unfold Octic.right Octic.val
  push_cast
  ring

private def test (f : Octic) : ℕ → Bool
  | 0 => f.coeffs.all (fun c => decide (0 ≤ c))
  | n+1 => f.coeffs.all (fun c => decide (0 ≤ c)) || (test f.left n && test f.right n)

private theorem leaf_sound {f : Octic} (h : f.coeffs.all (fun c => decide (0 ≤ c)) = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ f.val u v := by
  simp only [Octic.coeffs,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  unfold Octic.val
  positivity

private theorem test_sound {f : Octic} {n : ℕ} (h : test f n = true) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ f.val u v := by
  induction n generalizing f u v with
  | zero => exact leaf_sound h hu hv
  | succ n ih =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨l,r⟩
    · exact leaf_sound h hu hv
    rcases le_total u v with low | high
    · have z := ih l hu (show 0 ≤ (v-u)/2 by linarith)
      rwa [left_val, show u+2*((v-u)/2)=v by ring] at z
    · have z := ih r (show 0 ≤ (u-v)/2 by linarith) hv
      rwa [right_val, show 2*((u-v)/2)+v=u by ring] at z

private def Octic.negative (f : Octic) : Octic :=
  ⟨-f.c0, f.c1, -f.c2, f.c3, -f.c4, f.c5, -f.c6, f.c7, -f.c8⟩

private def Octic.positive (f : Octic) : Octic :=
  ⟨10^12-f.c0, -f.c1, -f.c2, -f.c3, -f.c4, -f.c5, -f.c6, -f.c7, -f.c8⟩


private theorem value_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    value (c::cs) x = (c:ℝ)+x*value cs x := rfl

private theorem value_nil (x : ℝ) : value [] x = 0 := rfl

private theorem negative_val (f : Octic) (u : ℝ) :
    f.negative.val u 1 = -value f.coeffs (-u) := by
  simp only [Octic.coeffs,Octic.negative,Octic.val,value_cons,value_nil]
  push_cast
  ring

private theorem positive_val (f : Octic) (u : ℝ) :
    f.positive.val u 1 = 10^12 - value f.coeffs u := by
  simp only [Octic.coeffs,Octic.positive,Octic.val,value_cons,value_nil]
  push_cast
  ring

def octicPass (cs : List ℤ) : Bool :=
  match parse cs with
  | some f => test f.negative 24 && test f.positive 24
  | none => false

/-- A passing octic is below the nonnegative-sum indicator on the entire real line. -/
theorem minorant_of_octicPass {cs : List ℤ} (h : octicPass cs = true) (x : ℝ) :
    value cs x ≤ 10^12*(if 0 ≤ x then 1 else 0) := by
  cases e : parse (cs) with
  | none => simp [octicPass,e] at h
  | some f =>
    simp only [octicPass,e,Bool.and_eq_true] at h
    rw [parse_correct e]
    split_ifs with hs
    · have z := test_sound h.2 hs (zero_le_one' ℝ)
      rw [positive_val] at z
      linarith
    · have z := test_sound h.1 (show 0 ≤ -x by linarith) (zero_le_one' ℝ)
      rw [negative_val, neg_neg] at z
      linarith

end MMSFormal.TwoMark.Archive
