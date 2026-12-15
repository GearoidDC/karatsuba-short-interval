module

import all Lean.Util.CollectAxioms

open Lean

/-- Audit the actual proof bodies across module boundaries. The lookup callback
always misses, so the collector cannot reuse exported axiom summaries. -/
public unsafe def main (args : List String) : IO Unit := do
  let mod :: decls := args | throw (IO.userError "expected a module and theorem names")
  if decls.isEmpty then throw (IO.userError "expected a theorem name")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    let env := env.setExporting false
    let names := decls.map String.toName
    for name in names do
      unless (env.checked.get.find? name).any (·.isTheorem) do
        throw (IO.userError s!"missing theorem: {name}")
    let results := CollectAxioms.runM env <|
      names.mapM fun name => CollectAxioms.collectAndGet (fun _ _ => none) name
    let expected := #[`propext, `Classical.choice, `Quot.sound].qsort Name.lt
    for (name, axioms) in names.zip results do
      IO.println s!"{name}: {axioms}"
      unless axioms == expected do
        throw (IO.userError s!"unexpected proof-body axioms for {name}")
