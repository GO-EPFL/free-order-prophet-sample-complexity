import Lean
import Lean.Util.CollectAxioms

/-! Audit the project modules transitively imported by the named roots.
This does not test coverage of unimported sources. -/
open Lean

private def projectRoot : Name := `FreeOrder

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private unsafe def audit (extra : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let additional := extra.toArray.map String.toName
  if additional.isEmpty then return 1
  let imports := additional.map (fun n => ({ module := n } : Import))
  let env ← importModules imports {} (loadExts := true)
  let env := env.setExporting false
  let imported := env.header.moduleNames
  let sources := imported.filter (fun name => projectRoot.isPrefixOf name)
  let mut failures := 0
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      let owner := imported[idx.toNat]!
      if projectRoot.isPrefixOf owner || additional.any (·.isPrefixOf owner) then
        acc.push name
      else acc
  if names.isEmpty || sources.isEmpty then
    IO.eprintln "No project declarations or sources found; run this checker from the repository root."
    return 1
  let check : CoreM (Array (Name × Array Name)) := names.mapM fun name => do
    let axioms ← collectAxioms name
    return (name, axioms.filter (fun a => !allowedAxioms.contains a))
  let results ← check.toIO' { fileName := "scripts/CheckScope.lean", fileMap := FileMap.ofString "" }
    { env := env }
  for (name, forbidden) in results do
    unless forbidden.isEmpty do
      IO.eprintln s!"{name}: disallowed axioms {forbidden}"
      failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"Verification failed ({failures} declaration/import violations)."
    return 1
  IO.println s!"Scope audit: {names.size} declarations in {sources.size} imported project modules."
  IO.println "Allowed axioms only: propext, Classical.choice, Quot.sound."
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  try
    audit args
  catch e =>
    IO.eprintln s!"Axiom check failed: {e}"
    return 1
