import Lean.Replay
import Lean.Util.Path

open Lean

/-- Recheck every compiled project declaration in an environment containing only
the upstream imports. All choices of project declarations come from the import
table, for which we also require the requested root module to be present. -/
def main (args : List String) : IO Unit := do
  let [rootName] := args | throw (IO.userError "expected a root module name")
  initSearchPath (← findSysroot)
  let root := rootName.toName
  let full ← importModules #[{ module := root }] {} 0
  let mut proj : NameSet := {}
  for mod in full.header.moduleNames do
    if ← (System.FilePath.mk s!"{mod}.lean").pathExists then
      proj := proj.insert mod
  unless proj.contains root do throw (IO.userError "run from the project source directory")
  let mut baseNames : NameSet := {}
  let mut constants : HashMap Name ConstantInfo := {}
  let mut theorems : Nat := 0
  let mut skipped : Array Name := #[]
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if proj.contains mod then
      for i in data.imports do
        unless proj.contains i.module do baseNames := baseNames.insert i.module
      IO.println s!"{mod}: {data.constants.size} compiled declarations"
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped.push ci.name
          continue
        if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
        if let .thmInfo _ := ci then theorems := theorems+1
        constants := constants.insert ci.name ci
  let imports := baseNames.toList.toArray.map fun n => { module := n : Import }
  let base ← importModules imports {} 0
  for (name, _) in constants.toList do
    if base.contains name then throw <| IO.userError s!"already in base: {name}"
  IO.println s!"kernel replay starting: {constants.size} declarations, {theorems} theorems"
  IO.println s!"unsafe or partial code-generator declarations excluded from the target environment: {skipped}"
  let checked ← base.replay constants
  for (n, _) in constants.toList do
    unless checked.contains n do throw <| IO.userError s!"absent after replay: {n}"
  IO.println s!"kernel replay passed: {constants.size} declarations, {theorems} theorems; project axioms 0"
