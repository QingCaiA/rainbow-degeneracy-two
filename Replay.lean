import Lean
import Lean.Replay

/-! Independently re-submit every project declaration from the compiled modules.
The base environment contains only the external imports. -/
open Lean

def isProject (n : Name) : Bool := (`Rainbow).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Rainbow}] {} 0
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut thms := 0
  let mut repeats := 0
  for name in source.header.moduleNames, data in source.header.moduleData do
    if isProject name then
      modules := modules + 1
      IO.println s!"{name}  {data.constants.size} declarations"
      for dep in data.imports do
        if !isProject dep.module && !deps.any (fun i => i.module == dep.module) then
          deps := deps.push dep
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"refusing to skip {ci.name}"
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"project axiom {ci.name}"
        -- Sibling modules can each request the same equation lemma from Lean.
        -- A repeated name is allowed only for identical theorem statements and proofs.
        if let some prev := decls[ci.name]? then
          match prev, ci with
          | .thmInfo old, .thmInfo new =>
            unless old.levelParams == new.levelParams && old.type == new.type &&
                old.value == new.value && old.all == new.all do
              throw <| IO.userError s!"different proofs for {ci.name}"
            repeats := repeats + 1
            IO.println s!"  identical theorem {ci.name}"
          | _, _ => throw <| IO.userError s!"unexpected duplicate {ci.name}"
        else
          if let .thmInfo _ := ci then thms := thms + 1
          decls := decls.insert ci.name ci
  if modules == 0 || thms == 0 then throw <| IO.userError "empty project"
  let base ← importModules deps {} 0
  if base.header.moduleNames.any isProject then
    throw <| IO.userError "project found in the base environment"
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"already in base: {n}"
  let checked ← base.replay decls
  for (n, _) in decls do
    unless checked.contains n do throw <| IO.userError s!"missing after replay: {n}"
  IO.println s!"{decls.size + repeats} entries, {repeats} identical repeats"
  IO.println s!"PASS kernel replay, {modules} modules, {decls.size} declarations, {thms} theorem declarations"
