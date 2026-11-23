import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPacking
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPackingBounds

namespace MMSFormal.Certificates.SignPolynomial

theorem Expr.nonnegative_of_packed (e : Expr) (h : e.packedPass = true) :
    ops.pos e.compile.n = true := by
  let s := e.scalar 1 1 1 1 true
  let bits := s.n.natAbs.log2+1
  let B : ℤ := 2^(bits+1)
  have hdeg : s.deg = e.compile.deg := (scalar_meta e 1 1 1 1 true).2
  have hnorm : (absSum e.compile.n : ℤ) ≤ s.n := compile_norm_le e
  have hmag : absSum e.compile.n ≤ s.n.natAbs := by
    exact_mod_cast hnorm.trans (Int.le_natAbs : s.n ≤ (s.n.natAbs : ℤ))
  refine packed_nonnegative e.compile.n (s.deg.x+1) (s.deg.v+1) (s.deg.z+1) (s.deg.d+1) bits
    (by rw [hdeg]; exact compile_fits e) (hmag.trans_lt Nat.lt_log2_self) ?_
  change maskOK bits _ (evalZ (B^_) (B^_) (B^_) B _) = true
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [scalar_signed (pow_nonneg hB _) (pow_nonneg hB _) (pow_nonneg hB _) hB]
  exact h

end MMSFormal.Certificates.SignPolynomial
