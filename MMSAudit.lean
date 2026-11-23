import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the numbered probability rows used by the public MMS proof. The 24-page
manuscript assumes the small-rank result; this project also proves it. Ordered-set
proofs and the analytic lemmas' internal rational comparisons have different units
and are not counted as archived probability rows. -/

namespace MMSAudit

open Lean Elab Command

private def fixedId (n k r : Nat) := s!"f{n}k{k}r{r}"

/-- The 25 rows of finite.json in the 24-page edition, using the Lean archive IDs. -/
private def highRows : List String :=
  let sizes : List (Nat × Nat × List Nat) :=
    [(33,8,[0,1,4]), (35,8,[0,1,2,4]), (37,8,[1,4]), (37,9,[0,1,4]),
     (38,9,[0,1,3]), (40,9,[0,1,3]), (41,10,[0,1,5]), (43,10,[0,1,2,4])]
  sizes.flatMap fun (n,k,rs) => rs.map (fixedId n k)

/-- Each of these small-rank slices uses all its original rows, starting at zero.
The isolated rows at (19,6), (22,7), and (23,7) are complement estimates. -/
private def lowRows : List String :=
  let sizes : List (Nat × Nat × Nat) :=
    [(21,5,21), (22,5,18), (23,5,18), (19,6,1), (25,6,18), (29,6,18),
     (22,7,1), (23,7,1), (29,7,18), (30,7,18), (31,7,18), (32,7,18), (33,7,18), (34,7,18)]
  sizes.flatMap fun (n,k,count) => (List.range count).map (fixedId n k)

private def bands : List String :=
  ["LowerCentral", "LowerPos85", "LowerPos95", "LowerPos105", "LowerPos115", "LowerPos125",
   "LowerPos135", "LowerPos145", "LowerPos150", "LowerPos155", "LowerNeg90", "LowerNeg100",
   "LowerNeg110", "LowerNeg120", "LowerNeg130", "LowerNeg140", "MiddleCentral",
   "ComplementMiddle", "ComplementLower1", "ComplementLower2", "ComplementLower3"]

private def octics : List String :=
  ["mid","upperA","upperB"].flatMap fun part =>
    (List.range 5).map fun i => s!"{part}{i+1}_pass"

/-- Blocks 0--5 contain 32 small-rank rows each. The first four parts of
block 6 supply the remaining 12. -/
private def smallSignBlocks : List String :=
  (List.range 6).flatMap (fun b => [s!"fixedBlock{b}_pass"] ++
      (List.range 11).map (fun i => s!"fixedBlock{b}Part{i}_pass")) ++
    (List.range 4).map (fun i => s!"fixedBlock6Part{i}_pass")

private def bandSignBlocks : List String :=
  "bandBlock0_pass" :: (List.range 8).map (fun i => s!"bandBlock0Part{i}_pass")

private def lowRectangles := (List.range 55).map fun i => s!"region{i+1}"

/-- Identify named proofs of archived scores. Bare data records can occur in
types and in algebraic inventory checks without contributing a score proof. -/
private def fixedScoreId? (n : Name) : Option String := do
  let .str ns s := n | none
  guard (ns == `MMSFormal.MomentTwelve.Fixed)
  let id ← match s.splitOn "_" with
    | [kind,id] => if ["score","pass","zero","partial"].contains kind then some id else none
    | ["tile",id,part] => if part.toNat?.isSome then some id else none
    | _ => none
  guard (id.startsWith "f")
  return id

private def retired (n : Name) : Bool :=
  let ns := n.getPrefix
  let s := match n with | .str _ leaf => leaf | _ => ""
  if ns == `MMSFormal.MomentTwelve.Archive then
    ["fixed_minorant","band_minorant"].contains s
  else if ns == `MMSFormal.OneMark.Continuous then
    ["minorant_of_mem","row_checks"].contains s
  else if ns == `MMSFormal.Certificates.LowerFour then
    s.endsWith "_checked" || ["slab1","slab2","slab3","slab4"].contains s
  else if ns == `MMSFormal.Certificates.LargeRoot then
    ["largestTree","population_bound","population_of_charts","allCharts",
     "cChecked","discChecked","packedConstants","packedDiscriminants"].contains s
  else if ns == `MMSFormal.TwoMark.Middle || ns == `MMSFormal.TwoMark.Upper then
    s.endsWith "_checked" || s.endsWith "_bound" ||
      ["bound_of_mem","rectangle1","rectangle2"].contains s
  else if ns == `MMSFormal.OneMark.Archive || ns == `MMSFormal.TwoMark.Archive then
    ["frame_margin","population_margin","count_of_moment_record",
     "shallow_box","deep_box","shallow_margin","deep_margin","shallow_count","deep_count"].contains s
  else false

private def checkIds (group : String) (actual expected : List String) : CommandElabM Unit := do
  let missing := expected.filter fun x => !actual.contains x
  let unexpected := actual.filter fun x => !expected.contains x
  if !missing.isEmpty || !unexpected.isEmpty || actual.length != expected.length then
    logError m!"{group}: found {actual.length}, expected {expected.length}; missing {missing.mergeSort}; unexpected {unexpected.mergeSort}"

inductive Scope where
  | literature | complete
  deriving BEq

def audit (root : Name) (scope : Scope) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? root | throwError "missing theorem {root}"
  let (_, st) := ((CollectAxioms.collect root).run env).run {}
  let literature := `MMSFormal.Literature.small_rank
  let allowed := [``propext, ``Classical.choice, ``Quot.sound] ++
    (if scope == .literature then [literature] else [])
  if scope == .complete && (env.find? literature).isSome then
    throwError "The complete module imported the literature axiom"
  if scope == .literature && (env.find? `MMSFormal.Edition24.small_rank_scores).isSome then
    throwError "The default module imported the complete small-rank score proofs"
  for ax in allowed do
    unless st.axioms.contains ax do throwError "missing expected dependency {ax} in {root}"
  for ax in st.axioms do
    unless allowed.contains ax do throwError "unexpected public-theorem axiom {ax}"
  let mut proofs := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if [`MMS, `MMS37, `MMSFormal].any (·.isPrefixOf mod.module) then
      for decl in data.constants do
        match decl with
        | .thmInfo _ | .axiomInfo _ => proofs := proofs.push decl.name
        | _ => pure ()
  let (_, allProofs) := ((proofs.forM CollectAxioms.collect).run env).run {}
  for ax in allProofs.axioms do
    unless allowed.contains ax do throwError "unexpected axiom {ax} in an imported project declaration"
  let mut fixed := []
  let mut rectangles := []
  let mut band := []
  let mut octic := []
  let mut highSigns := []
  let mut smallBlocks := []
  let mut bandBlocks := []
  let mut selectedSigns := []
  let mut obsolete := []
  for decl in st.visited.toList do
    let some (.thmInfo _) := env.find? decl | continue
    let n := (privateToUserName? decl).getD decl
    if let some id := fixedScoreId? n then
      unless fixed.contains id do fixed := id :: fixed
    if retired n || (scope == .literature &&
        ((`MMSFormal.Hand).isPrefixOf n || n == `MMSFormal.Assembly.smallRanks)) then
      obsolete := n.toString :: obsolete
    if let .str ns leaf := n then
      if ns == `MMSFormal.Edition24.FixedEight && leaf.startsWith "signs_f" then
        highSigns := leaf.drop 6 :: highSigns
      if ns == `MMSFormal.MomentTwelve.Archive && leaf.endsWith "_pass" then
        if leaf.startsWith "fixedBlock" then smallBlocks := leaf :: smallBlocks
        if leaf.startsWith "bandBlock" then bandBlocks := leaf :: bandBlocks
      if n == `MMSFormal.OneMark.Continuous.signs then
        selectedSigns := n.toString :: selectedSigns
      if ns == `MMSFormal.TwoMark.Fixed && leaf.startsWith "region" &&
          (leaf.drop 6).toNat?.isSome then
        rectangles := leaf :: rectangles
      if ns == `MMSFormal.OneMark.Continuous && leaf.endsWith "_pass" then
        octic := leaf :: octic
      if let .str parent row := ns then
        if parent == `MMSFormal.MomentTwelve.Band && leaf == "checked" then band := row :: band
  let isSmall := fun id : String => match id.splitOn "k" with
    | [_, tail] => ((tail.splitOn "r").head?.bind String.toNat?).any (· ≤ 7)
    | _ => false
  let (low, high) := fixed.partition isSmall
  let small := fun xs : List String => if scope == .complete then xs else []
  checkIds "Fixed rows at rank at least eight" high highRows
  checkIds "Fixed small-rank rows" low (if scope == .literature then [] else lowRows)
  checkIds "Small-rank two-mark rectangles" rectangles (small lowRectangles)
  checkIds "Continuous moment rows" band bands
  checkIds "Continuous octic rows" octic octics
  checkIds "Pointwise upper-rank fixed minorants" highSigns highRows
  checkIds "Pointwise small-rank fixed minorants" smallBlocks (small smallSignBlocks)
  checkIds "Pointwise band minorants" bandBlocks bandSignBlocks
  checkIds "Continuous octic pointwise check" selectedSigns
    ["MMSFormal.OneMark.Continuous.signs"]
  checkIds "Retired marked proofs and whole-archive minorants" obsolete []
  logInfo m!"{root}: {high.length} high-rank fixed + {band.length} continuous moment + {octic.length} continuous octic rows = {high.length+band.length+octic.length} manuscript rows. Additional small-rank proofs: {low.length} fixed rows and {rectangles.length} rectangles."

end MMSAudit
