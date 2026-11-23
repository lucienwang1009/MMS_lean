import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightData

set_option maxHeartbeats 2000000

namespace MMSFormal.PolynomialMinorant
open TwoMark.Archive (value)

open MMSFormal.Certificates.LargeRoot

/-! Homogenize each univariate polynomial on a half-line. A leaf is valid
if every coefficient of its homogeneous polynomial is nonnegative. Bisecting
the positive quadrant in the coordinate u/(u+v) gives two new forms. -/

private structure Form where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ

private def parse : List ℤ → Option Form
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] => some ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  | _ => none

private def Form.coeffs (f : Form) := [f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8, f.c9, f.c10, f.c11, f.c12]

private theorem parse_correct {cs f} (h : parse cs = some f) : cs = f.coeffs := by
  unfold parse at h
  split at h
  · cases h; rfl
  · contradiction

private def Form.val (f : Form) (u v : ℝ) : ℝ :=
f.c0*v^12 +
    f.c1*u^1*v^11 +
    f.c2*u^2*v^10 +
    f.c3*u^3*v^9 +
    f.c4*u^4*v^8 +
    f.c5*u^5*v^7 +
    f.c6*u^6*v^6 +
    f.c7*u^7*v^5 +
    f.c8*u^8*v^4 +
    f.c9*u^9*v^3 +
    f.c10*u^10*v^2 +
    f.c11*u^11*v^1 +
    f.c12*u^12

private def Form.left (f : Form) : Form :=
  ⟨4096*(f.c0),
   2048*(12*f.c0 + f.c1),
   1024*(66*f.c0 + 11*f.c1 + f.c2),
   512*(220*f.c0 + 55*f.c1 + 10*f.c2 + f.c3),
   256*(495*f.c0 + 165*f.c1 + 45*f.c2 + 9*f.c3 + f.c4),
   128*(792*f.c0 + 330*f.c1 + 120*f.c2 + 36*f.c3 + 8*f.c4 + f.c5),
   64*(924*f.c0 + 462*f.c1 + 210*f.c2 + 84*f.c3 + 28*f.c4 + 7*f.c5 + f.c6),
   32*(792*f.c0 + 462*f.c1 + 252*f.c2 + 126*f.c3 + 56*f.c4 + 21*f.c5 + 6*f.c6 + f.c7),
   16*(495*f.c0 + 330*f.c1 + 210*f.c2 + 126*f.c3 + 70*f.c4 + 35*f.c5 + 15*f.c6 + 5*f.c7 + f.c8),
   8*(220*f.c0 + 165*f.c1 + 120*f.c2 + 84*f.c3 + 56*f.c4 + 35*f.c5 + 20*f.c6 + 10*f.c7 + 4*f.c8 + f.c9),
   4*(66*f.c0 + 55*f.c1 + 45*f.c2 + 36*f.c3 + 28*f.c4 + 21*f.c5 + 15*f.c6 + 10*f.c7 + 6*f.c8 + 3*f.c9 + f.c10),
   2*(12*f.c0 + 11*f.c1 + 10*f.c2 + 9*f.c3 + 8*f.c4 + 7*f.c5 + 6*f.c6 + 5*f.c7 + 4*f.c8 + 3*f.c9 + 2*f.c10 + f.c11),
   f.c0 + f.c1 + f.c2 + f.c3 + f.c4 + f.c5 + f.c6 + f.c7 + f.c8 + f.c9 + f.c10 + f.c11 + f.c12⟩

private def Form.right (f : Form) : Form :=
  ⟨f.c0 + f.c1 + f.c2 + f.c3 + f.c4 + f.c5 + f.c6 + f.c7 + f.c8 + f.c9 + f.c10 + f.c11 + f.c12,
   2*(f.c1 + 2*f.c2 + 3*f.c3 + 4*f.c4 + 5*f.c5 + 6*f.c6 + 7*f.c7 + 8*f.c8 + 9*f.c9 + 10*f.c10 + 11*f.c11 + 12*f.c12),
   4*(f.c2 + 3*f.c3 + 6*f.c4 + 10*f.c5 + 15*f.c6 + 21*f.c7 + 28*f.c8 + 36*f.c9 + 45*f.c10 + 55*f.c11 + 66*f.c12),
   8*(f.c3 + 4*f.c4 + 10*f.c5 + 20*f.c6 + 35*f.c7 + 56*f.c8 + 84*f.c9 + 120*f.c10 + 165*f.c11 + 220*f.c12),
   16*(f.c4 + 5*f.c5 + 15*f.c6 + 35*f.c7 + 70*f.c8 + 126*f.c9 + 210*f.c10 + 330*f.c11 + 495*f.c12),
   32*(f.c5 + 6*f.c6 + 21*f.c7 + 56*f.c8 + 126*f.c9 + 252*f.c10 + 462*f.c11 + 792*f.c12),
   64*(f.c6 + 7*f.c7 + 28*f.c8 + 84*f.c9 + 210*f.c10 + 462*f.c11 + 924*f.c12),
   128*(f.c7 + 8*f.c8 + 36*f.c9 + 120*f.c10 + 330*f.c11 + 792*f.c12),
   256*(f.c8 + 9*f.c9 + 45*f.c10 + 165*f.c11 + 495*f.c12),
   512*(f.c9 + 10*f.c10 + 55*f.c11 + 220*f.c12),
   1024*(f.c10 + 11*f.c11 + 66*f.c12),
   2048*(f.c11 + 12*f.c12),
   4096*(f.c12)⟩

private theorem left_val (f : Form) (u v : ℝ) : f.left.val u v = f.val u (u+2*v) := by
  unfold Form.left Form.val
  push_cast
  ring

private theorem right_val (f : Form) (u v : ℝ) : f.right.val u v = f.val (2*u+v) v := by
  unfold Form.right Form.val
  push_cast
  ring

private def test (f : Form) : ℕ → Bool
  | 0 => f.coeffs.all (fun c => decide (0 ≤ c))
  | n+1 => f.coeffs.all (fun c => decide (0 ≤ c)) || (test f.left n && test f.right n)

private theorem leaf_sound {f : Form} (h : f.coeffs.all (fun c => decide (0 ≤ c)) = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ f.val u v := by
  simp only [Form.coeffs,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  unfold Form.val
  positivity

private theorem test_sound {f : Form} {n : ℕ} (h : test f n = true) {u v : ℝ}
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

private def Form.negative (f : Form) : Form :=
  ⟨-f.c0, f.c1, -f.c2, f.c3, -f.c4, f.c5, -f.c6, f.c7, -f.c8, f.c9, -f.c10, f.c11, -f.c12⟩

private def Form.positive (f : Form) (scale : ℤ) : Form :=
  ⟨scale-f.c0, -f.c1, -f.c2, -f.c3, -f.c4, -f.c5, -f.c6, -f.c7, -f.c8, -f.c9, -f.c10, -f.c11, -f.c12⟩

private theorem value_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    value (c::cs) x = (c:ℝ)+x*value cs x := rfl

private theorem value_nil (x : ℝ) : value [] x = 0 := rfl

private theorem negative_val (f : Form) (u : ℝ) :
    f.negative.val u 1 = -value f.coeffs (-u) := by
  simp only [Form.coeffs,Form.negative,Form.val,value_cons,value_nil]
  push_cast
  ring

private theorem positive_val (f : Form) (scale : ℤ) (u : ℝ) :
    (f.positive scale).val u 1 = scale - value f.coeffs u := by
  simp only [Form.coeffs,Form.positive,Form.val,value_cons,value_nil]
  push_cast
  ring

private def checkForm (cs : List ℤ) (scale : ℤ) : Bool :=
  match parse cs with
  | some f => test f.negative 24 && test (f.positive scale) 24
  | none => false

/-- A passing octic is below the nonnegative-sum indicator on the entire real line. -/
private theorem form_sound {cs : List ℤ} {scale : ℤ} (h : checkForm cs scale = true) (x : ℝ) :
    value cs x ≤ scale*(if 0 ≤ x then 1 else 0) := by
  cases e : parse (cs) with
  | none => simp [checkForm,e] at h
  | some f =>
    simp only [checkForm,e,Bool.and_eq_true] at h
    rw [parse_correct e]
    split_ifs with hs
    · have z := test_sound h.2 hs (zero_le_one' ℝ)
      rw [positive_val] at z
      linarith
    · have z := test_sound h.1 (show 0 ≤ -x by linarith) (zero_le_one' ℝ)
      rw [negative_val, neg_neg] at z
      linarith

/-- Padding low-degree rows preserves the Horner polynomial, also at zero. -/
private theorem zero_tail (cs : List ℤ) (n : ℕ) (x : ℝ) :
    value (cs ++ List.replicate n 0) x = value cs x := by
  induction cs with
  | nil =>
    simp only [List.nil_append,value_nil]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value_cons,ih]
  | cons c cs ih => simp only [List.cons_append,value_cons,ih]

/-- A single projective checker for all archived degrees through twelve. -/
def check (cs : List ℤ) (scale : ℤ) : Bool :=
  checkForm (cs ++ List.replicate (13-cs.length) 0) scale

theorem sound {cs : List ℤ} {scale : ℤ} (h : check cs scale = true) (x : ℝ) :
    value cs x ≤ scale*(if 0 ≤ x then 1 else 0) := by
  simpa only [zero_tail] using form_sound h x

end MMSFormal.PolynomialMinorant
