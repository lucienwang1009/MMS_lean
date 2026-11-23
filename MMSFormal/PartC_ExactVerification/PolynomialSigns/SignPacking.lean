import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPackingModel
import Mathlib.Tactic.Linarith

namespace MMSFormal.Certificates.SignPolynomial

private def pad (n : ℕ) (xs : List ℤ) := xs ++ List.replicate (n-xs.length) 0
private def concat (n : ℕ) (f : α → List ℤ) (xs : List α) :=
  xs.flatMap (fun a => pad n (f a))

private theorem length_pad {n : ℕ} {s : List ℤ} (hs : s.length ≤ n) :
    (pad n s).length = n := by simp [pad]; omega

private theorem length_concat {n : ℕ} {f : α → List ℤ} (s : List α)
    (hs : ∀ a ∈ s, (f a).length ≤ n) : (concat n f s).length = s.length*n := by
  induction s with
  | nil => simp [concat]
  | cons a s ih =>
    simp only [concat,List.flatMap_cons,List.length_append, List.length_cons]
    rw [length_pad (hs a (by simp)),show (List.flatMap (fun a => pad n (f a)) s).length = s.length*n from
      ih (fun b hb => hs b (.tail _ hb))]
    rw [Nat.add_mul,one_mul,add_comm]

private theorem eval_append (B : ℤ) (s t : List ℤ) :
    zhorner id B (s++t) = zhorner id B s + B^s.length*zhorner id B t := by
  induction s with
  | nil => simp [zhorner]
  | cons a s ih => simp only [List.cons_append,zhorner,List.length_cons,pow_succ,ih]; ring

private theorem eval_zeroes (B : ℤ) (n : ℕ) : zhorner id B (List.replicate n 0) = 0 := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ,zhorner,ih]

private theorem eval_concat (B : ℤ) (n : ℕ) (f : α → List ℤ) (xs : List α)
    (hs : ∀ a ∈ xs, (f a).length ≤ n) :
    zhorner id B (concat n f xs) = zhorner (fun a => zhorner id B (f a)) (B^n) xs := by
  induction xs with
  | nil => rfl
  | cons a s ih =>
    change zhorner id B (pad n (f a) ++ concat n f s) = _
    rw [eval_append,length_pad (hs a (by simp)),ih (fun b hb => hs b (.tail _ hb))]
    simp [zhorner,pad,eval_append,eval_zeroes]

private theorem weight_concat (n : ℕ) (f : α → List ℤ) (xs : List α) :
    weight Int.natAbs (concat n f xs) = weight (fun a => weight Int.natAbs (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change weight Int.natAbs (pad n (f a) ++ concat n f xs) = _
    simpa [weight,pad] using congrArg (fun k => weight Int.natAbs (f a) + k) ih

private theorem mem_concat (n : ℕ) (f : α → List ℤ) {s : List α} {a : α} (ha : a ∈ s)
    {j : ℤ} (hj : j ∈ f a) : j ∈ concat n f s := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_append_left _ hj⟩

private def word (k : ℕ) := 2^(k+1)
private def lane (k : ℕ) := 2^k

private def units (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base*units base n

private theorem geom (r n : ℕ) : 1+r*units (r+1) n = (r+1)^n := by
  induction n with
  | zero => simp [units]
  | succ n h => rw [pow_succ,←h,units]; ring

private theorem mask_eq (bits n : ℕ) : signMask bits n = lane bits*units (word bits) n := by
  let r := word bits - 1
  have h : 1 < word bits := by dsimp [word]; exact Nat.one_lt_two_pow (by omega)
  have hr : r+1=word bits := by dsimp [r];omega
  have eq := geom r n
  rw [hr] at eq
  dsimp only [signMask]
  rw [pow_mul]
  change _ * (((word bits)^n-1)/r) = _
  rw [← eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by dsimp [r];omega)]
  rfl

private def packNat (bits : ℕ) : List ℤ → ℕ
  | [] => 0
  | a::xs => word bits * packNat bits xs + (a+lane bits).toNat

private theorem pack_eq (bits : ℕ) (xs : List ℤ)
    (hb : ∀ a ∈ xs, a.natAbs < lane bits) :
    (packNat bits xs : ℤ) = zhorner id (word bits) xs + signMask bits xs.length := by
  rw [mask_eq]
  induction xs with
  | nil => simp [packNat,units,zhorner]
  | cons a xs ih =>
    have ab := hb a (.head _)
    have abo : 0 ≤ a+(lane bits : ℕ) := by omega
    simp only [packNat,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg abo, List.length_cons,
      zhorner,id_eq,units,Nat.cast_one,ih (fun b h => hb b (.tail _ h))]
    ring

private theorem packed_list_pos (bits : ℕ) (xs : List ℤ) (hb : ∀ a ∈ xs, a.natAbs < lane bits)
    (htest : packNat bits xs &&& signMask bits xs.length = signMask bits xs.length) :
    ∀ a ∈ xs, 0 ≤ a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ab := hb a (.head _)
    have abo : 0 ≤ a+(lane bits : ℕ) := by omega
    have w : word bits = 2*lane bits := by simp [word,lane,pow_succ,Nat.mul_comm]
    have hp : 0 < lane bits := by dsimp [lane]; positivity
    have hM : lane bits < word bits := by omega
    have hA : (a+(lane bits:ℕ)).toNat < word bits := by omega
    have m : signMask bits (xs.length+1) = word bits * signMask bits xs.length + lane bits := by
      rw [mask_eq,mask_eq,units];ring
    simp only [List.length_cons,packNat,m] at htest
    have hd := congrArg (fun u : ℕ => u.testBit bits) htest
    dsimp at hd
    have low (q h : ℕ) (hh : h < word bits) :
        (word bits*q+h).testBit bits = h.testBit bits := by
      change (2^(bits+1)*q+h).testBit bits = _
      rw [Nat.testBit_two_pow_mul_add q hh]
      simp
    rw [Nat.testBit_and,low _ _ hM,low _ _ hA] at hd
    have htrue : (lane bits).testBit bits = true := Nat.testBit_two_pow_self
    rw [htrue,Bool.and_true] at hd
    have ha : 0 ≤ a := by
      by_contra! hn
      have ha' : (a+(lane bits:ℕ)).toNat < 2^bits := by change _ < lane bits; omega
      rw [Nat.testBit_lt_two_pow ha'] at hd
      contradiction
    have high (q h : ℕ) (hh : h < word bits) : (word bits*q+h) >>> (bits+1) = q := by
      rw [Nat.shiftRight_eq_div_pow]; change (word bits*q+h)/word bits=q
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hh,Nat.add_zero]
    have t := congrArg (fun u : ℕ => u >>> (bits+1)) htest
    dsimp at t
    rw [Nat.shiftRight_and_distrib,high _ _ hA,high _ _ hM] at t
    exact List.forall_mem_cons.mpr ⟨ha,ih (fun b h => hb b (.tail _ h)) t⟩

private theorem eval_congr (q : ℤ) (f g : α → ℤ) (s : List α)
    (h : ∀ a ∈ s, f a = g a) : zhorner f q s = zhorner g q s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [zhorner,h a (.head _),ih (fun b hb => h b (.tail _ hb))]

private theorem weight_pad (n : ℕ) (s : List ℤ) :
    weight Int.natAbs (pad n s) = weight Int.natAbs s := by simp [weight,pad]

private theorem le_of_mem_sum {a : ℕ} {s : List ℕ} (h : a ∈ s) : a ≤ s.sum := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · simp
    · simpa only [List.sum_cons] using (ih hs).trans (Nat.le_add_left _ _)

/-- Four-variable Kronecker substitution with guarded signed lanes.
A single packed evaluation and one bitwise test certify every coefficient. -/
theorem packed_nonnegative (p : P) (nx nv nz nd bits : ℕ) (fit : Fits p nx nv nz nd)
    (small : absSum p < 2^bits)
    (pass : let B : ℤ := 2^(bits+1)
      maskOK bits (nx*nv*nz*nd) (evalZ (B^(nv*nz*nd)) (B^(nz*nd)) (B^nd) B p) = true) :
    ops.pos p = true := by
  let B : ℤ := word bits
  let f := concat nd (id : List ℤ → List ℤ)
  let g := concat (nz*nd) f
  let N := nx*nv*nz*nd
  let flat := pad N (concat (nv*nz*nd) g p)
  have rows {l} (hl : l ∈ p) {j} (hj : j ∈ l) :
      (f j).length ≤ nz*nd :=
    (length_concat j (fit.2 _ hl |>.2 j hj |>.2)).le.trans
      (Nat.mul_le_mul_right nd (fit.2 _ hl |>.2 j hj |>.1))
  have planes {l} (hl : l ∈ p) : (g l).length ≤ nv*nz*nd := by
    calc (g l).length = l.length*(nz*nd) := length_concat l (fun _ h => rows hl h)
         _ ≤ nv*(nz*nd) := Nat.mul_le_mul_right _ (fit.2 _ hl |>.1)
         _ = _ := by ring
  have size : (concat (nv*nz*nd) g p).length ≤ N := by
    calc _ = p.length*(nv*nz*nd) := length_concat p (fun _ h => planes h)
         _ ≤ nx*(nv*nz*nd) := Nat.mul_le_mul_right _ fit.1
         _ = N := by dsimp [N]; ring
  have len : flat.length = N := length_pad size
  have hu : weight Int.natAbs flat = absSum p := by
    dsimp only [flat]
    rw [weight_pad,weight_concat]
    simp only [g,f,weight_concat,id_eq,absSum]
  have hsum : zhorner id B flat = evalZ (B^(nv*nz*nd)) (B^(nz*nd)) (B^nd) B p := by
    dsimp only [flat,pad]
    rw [eval_append,eval_zeroes,mul_zero,add_zero,eval_concat _ _ _ _ (fun _ h => planes h)]
    apply eval_congr
    intro l hl
    dsimp only [g]
    rw [eval_concat _ _ _ _ (fun _ h => rows hl h)]
    apply eval_congr
    intro j hj
    exact eval_concat B nd id j (fit.2 _ hl |>.2 j hj |>.2)
  have small' : ∀ a ∈ flat, a.natAbs < lane bits := by
    intro a ha
    have mem : a.natAbs ∈ flat.map Int.natAbs := List.mem_map.mpr ⟨a,ha,rfl⟩
    exact ((le_of_mem_sum mem).trans_eq hu).trans_lt small
  have ev : (B:ℤ) = 2^(bits+1) := by simp [B,word]
  dsimp only at pass
  rw [← ev,← hsum] at pass
  have chk := of_decide_eq_true (p := _ = _) pass
  change ((zhorner id B flat + signMask bits N).toNat &&& signMask bits N) = signMask bits N at chk
  have link := pack_eq bits flat small'
  change (packNat bits flat : ℤ) = zhorner id B flat + ↑(signMask bits flat.length) at link
  rw [←len,←link,Int.toNat_natCast] at chk
  have hpos := packed_list_pos bits flat small' chk
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro a ha
  exact decide_eq_true (hpos a (List.mem_append_left _ (mem_concat _ _ hl
    (mem_concat _ _ hj (mem_concat nd id hk ha)))))

end MMSFormal.Certificates.SignPolynomial
