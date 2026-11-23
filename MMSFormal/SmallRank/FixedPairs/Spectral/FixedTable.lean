import MMSFormal.Part05StartingInterval.FixedPairs.SpectralComparison
import MMSFormal.Part05StartingInterval.StartingPairs

namespace MMSFormal.Spectral

def fixedCases : List FixedCase :=
  [⟨21,5,8/5,159/1000,161/1000⟩, ⟨22,5,8/5,146/1000,162/1000⟩,
   ⟨23,5,8/5,134/1000,164/1000⟩, ⟨25,6,8/5,167/1000,180/1000⟩,
   ⟨29,6,8/5,128/1000,163/1000⟩, ⟨29,7,8/5,173/1000,180/1000⟩,
   ⟨30,7,8/5,162/1000,180/1000⟩, ⟨31,7,8/5,153/1000,160/1000⟩,
   ⟨32,7,8/5,144/1000,161/1000⟩, ⟨33,7,8/5,136/1000,161/1000⟩,
   ⟨34,7,8/5,130/1000,162/1000⟩]

theorem fixedCases_sizes : fixedCases.map (fun row => (row.n,row.k)) =
    Assembly.fixedPairs.filter (fun w => decide (w.2 ≤ 7)) := rfl

end MMSFormal.Spectral
