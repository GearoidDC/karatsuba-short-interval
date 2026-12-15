import LeanChecker

/-! Invoke the stock kernel replay for one exact module. The standalone
leanchecker executable also searches for all modules under a supplied prefix.
On the GRH cache that search spans more than 149,000 modules. This driver
uses the same replay function with the exact name supplied by the caller.
It is an audit executable and is never imported by the theorem files. -/

open Lean

unsafe def replayRequestedModule : IO Unit := do
  let some requested ← IO.getEnv "LEAN_REPLAY_MODULE" | throw <| IO.userError "Set LEAN_REPLAY_MODULE"
  let target := requested.toName
  if target.isAnonymous then throw <| IO.userError "Expected a module name"
  initSearchPath (← findSysroot)
  IO.println s!"Replaying {target}"
  replayFromImports target
  IO.println s!"Kernel replay passed for {target}"

#eval replayRequestedModule
