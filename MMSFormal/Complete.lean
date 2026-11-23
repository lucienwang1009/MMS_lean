import MMSFormal.Part05StartingInterval.StartingInterval
import MMSFormal.SmallRank.FixedPairs.FixedRouting
import MMSFormal.SmallRank.OrderedProofs.HandCases
import MMSFormal.SmallRank.PacketCases

namespace MMSFormal.Complete
open Finset MMS Edition24
open private normalized finite_cases from MMSFormal.Part05StartingInterval.StartingInterval
open Assembly (smallInitial)

private theorem smallFixed {α : Type*} [DecidableEq α] {n k : ℕ}
    (scores : SmallRankScores) (sz : (n,k) ∈ Assembly.fixedPairs)
    (hk : 2 ≤ k) (low : k ≤ 7) (hn : 4*k < n) : Star α n k :=
  normalized hk hn (fun P => fixed_small P sz low scores)

private theorem packets {α : Type*} [DecidableEq α] {n k : ℕ} (scores : SmallRankScores)
    (h : (n,k) ∈ Assembly.packetPairs) : Star α n k :=
  Assembly.packet_cases Hand.hand
    (smallFixed scores (by decide) (by decide) (by decide) (by decide))
    (smallFixed scores (by decide) (by decide) (by decide) (by decide)) h

/-- The kernel-checked implementation of the literature entry's small-rank premise. -/
theorem small_rank {α : Type*} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (low : k ≤ 7) (hl : 4*k < n) (hr : n < 5*k) : Star α n k := by
  by_cases h3 : k ≤ 3
  · exact smallInitial hk h3 hl hr
  rcases finite_cases (by omega) (by omega) (by omega) hl hr
      (fun h => by have := h.1; omega) (fun h => by have := h.1; omega)
      (fun h => by have := h.1; omega) with h | h | h
  · exact Hand.hand h
  · exact packets small_rank_scores h
  · exact smallFixed small_rank_scores h (by omega) low hl

/-- MMS with the small-rank starting strip proved by the original Lean certificates. -/
theorem manickam_miklos_singhi {n k : ℕ} (hk : 0 < k) (hn : 4*k ≤ n)
    (x : Fin n → ℝ) (htotal : 0 ≤ ∑ i, x i) :
    (n-1).choose (k-1) ≤ ((univ.powersetCard k).filter (fun I => 0 ≤ ∑ i ∈ I, x i)).card :=
  star_of_small_rank (fun hk hs hl hu => small_rank hk hs hl hu) hk hn univ (by simp) x htotal

end MMSFormal.Complete
