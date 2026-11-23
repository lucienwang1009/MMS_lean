import MMSFormal.SmallRank.RanksOneToThree
import MMSFormal.Part02MainResults.Grouping
import MMSFormal.Part05StartingInterval.StartingPairs

namespace MMSFormal.Assembly
open MMS

/-- The actual packet records use the uniform packet lift. Two use rank-five
fixed estimates; the others descend to ranks at most three or the two ordered rank-four cases. -/
theorem packet_cases {α : Type*} [DecidableEq α]
    (hand : ∀ {n k}, (n,k) ∈ handPairs → Star α n k)
    (five21 : Star α 21 5) (five22 : Star α 22 5) :
    ∀ {n k}, (n,k) ∈ packetPairs → Star α n k := by
  have a : Star α 9 2 := smallRanks (by decide) (by decide) (by decide)
  have b : Star α 13 3 := smallRanks (by decide) (by decide) (by decide)
  have c : Star α 14 3 := smallRanks (by decide) (by decide) (by decide)
  have e : Star α 17 4 := hand (by decide)
  have f : Star α 19 4 := hand (by decide)
  have lift {m s : ℕ} (base : Star α m s) (d : ℕ) (hs : 0 < s) (hm : s ≤ m) (hd : 0 < d) :
      Star α (m*d) (s*d) := star_packets hs hm hd base
  intro n k mem
  simp only [packetPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact lift a 2 (by decide) (by decide) (by decide)
  · exact lift b 2 (by decide) (by decide) (by decide)
  · exact lift a 3 (by decide) (by decide) (by decide)
  · exact lift c 2 (by decide) (by decide) (by decide)
  · exact lift e 2 (by decide) (by decide) (by decide)
  · exact lift a 4 (by decide) (by decide) (by decide)
  · exact lift f 2 (by decide) (by decide) (by decide)
  · exact lift b 3 (by decide) (by decide) (by decide)
  · exact lift c 3 (by decide) (by decide) (by decide)
  · exact lift five21 2 (by decide) (by decide) (by decide)
  · exact lift five22 2 (by decide) (by decide) (by decide)
  · exact lift a 5 (by decide) (by decide) (by decide)

end MMSFormal.Assembly
