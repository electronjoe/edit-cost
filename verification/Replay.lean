import Lean
import Lean.Replay

/-!
Replay the compiled project in a fresh kernel environment. The input environment
supplies declarations only. No EditCost modules are imported into the target.
Run from the repository root after lake build.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `EditCost}] {}
  let base ← importModules #[{module := `Init}, {module := `Std}] {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  for mod in source.header.moduleNames, data in source.header.moduleData do
    unless (`EditCost).isPrefixOf mod do continue
    for c in data.constants do
      -- Lean's replay omits unsafe and partial code. Only permit these flags
      -- for internal compiler helpers, never for a user-facing declaration.
      if c.isUnsafe || c.isPartial then
        unless c.name.isInternal do
          throw <| IO.userError s!"Cannot replay {c.name}"
        continue
      if c.isAxiom || c.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Axiom or placeholder in {c.name}"
      if base.contains c.name then
        throw <| IO.userError s!"Already present before replay: {c.name}"
      -- Several modules can generate the same equation lemma.
      project := project.insert c.name c

  let checked ← base.replay project
  for (name, _) in project do
    unless checked.contains name do
      throw <| IO.userError s!"Missing after kernel replay: {name}"

  -- Check that every reported theorem is a theorem in the claimed module,
  -- even when its name belongs to a different namespace from that module.
  let rows ← IO.FS.lines "verification/theorems.tsv"
  let mut count := 0
  for line in rows.toList.drop 1 do
    let [_, path, theoremName, _] := line.splitOn "\t"
      | throw <| IO.userError s!"Malformed theorem row: {line}"
    let name := theoremName.toName
    let mod := ((path.dropRight 5).replace "/" ".").toName
    let some idx := source.getModuleIdxFor? name
      | throw <| IO.userError s!"Missing theorem {name}"
    unless source.header.moduleNames[idx.toNat]! == mod && project.contains name &&
        ((checked.find? name).any (·.isTheorem)) do
      throw <| IO.userError s!"Expected a checked theorem {name} in {mod}"
    count := count + 1
  if count == 0 then throw <| IO.userError "Empty theorem inventory"
  IO.println s!"Kernel replay: {project.size} declarations, including {count} listed theorems."
