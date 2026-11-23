import MMSFormal.Part02MainResults.Propagation

namespace MMSFormal.Literature

/-- The small-rank MMS theorem restricted to the open starting strip.
The 24-page proof cites Marino and Chiaselotti (2002) for rank three and
Hartke and Stolee (2014) for ranks four through seven. -/
axiom small_rank {α : Type*} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hsmall : k ≤ 7) (hl : 4*k < n) (hu : n < 5*k) : MMS.Star α n k

end MMSFormal.Literature
