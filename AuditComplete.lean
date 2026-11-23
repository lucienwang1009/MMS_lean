import MMSFormal.Complete
import MMSAudit

example (n k : ℕ) (hk : 0 < k) (hn : 4*k ≤ n) (x : Fin n → ℝ)
    (total : 0 ≤ ∑ i, x i) :
    Nat.choose (n-1) (k-1) ≤
      ((Finset.univ.powersetCard k).filter (fun I => 0 ≤ ∑ i ∈ I, x i)).card :=
  MMSFormal.Complete.manickam_miklos_singhi hk hn x total

#print axioms MMSFormal.Complete.manickam_miklos_singhi
run_cmd MMSAudit.audit ``MMSFormal.Complete.manickam_miklos_singhi .complete
