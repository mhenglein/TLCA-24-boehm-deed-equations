import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Util.CollectAxioms
import FrontierResearch

/- Enumerate the compiled project, independently of the expected sets in audit.json.
   Include proof-valued structure projections with source locations. -/
open Lean

run_cmd do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    unless mod.getRoot == `FrontierResearch do continue
    IO.println s!"MODULE {mod}"
    for info in data.constants do
      let name := info.name
      if let .axiomInfo _ := info then
        throwError "unexpected project axiom {name}"
      unless info.isTheorem do continue
      let some _ ← findDeclarationRangesCore? name | continue
      let axioms ← collectAxioms name
      IO.println s!"THEOREM {name} {String.intercalate "," (axioms.toList.map toString)}"
