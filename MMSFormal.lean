import MMSFormal.Part05StartingInterval.StartingInterval
import MMSFormal.SmallRank.Literature

namespace MMSFormal
open Finset

/-- MMS with the cited small-rank starting strip supplied by the literature. -/
theorem manickam_miklos_singhi {n k : ℕ} (hk : 0 < k) (hn : 4*k ≤ n)
    (x : Fin n → ℝ) (htotal : 0 ≤ ∑ i, x i) :
    (n-1).choose (k-1) ≤ ((univ.powersetCard k).filter (fun I => 0 ≤ ∑ i ∈ I, x i)).card :=
  Edition24.star_of_small_rank (fun hk hs hl hu => Literature.small_rank hk hs hl hu)
    hk hn univ (by simp) x htotal

end MMSFormal
