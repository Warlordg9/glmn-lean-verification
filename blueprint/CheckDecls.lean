import Lean

open Lean

/-- Check the actual environment produced by Lake. In this repository the
first namespace component of every blueprint declaration is its module. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Usage: lake exe checkdecls blueprint/lean_decls"
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let names := lines.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  if names.isEmpty then throw <| IO.userError "Empty blueprint declaration list"
  let mut modules : Array Import := #[]
  for name in names do
    let moduleName := ((name.splitOn ".").head!).toName
    unless modules.any (·.module == moduleName) do
      modules := modules.push { module := moduleName }
  initSearchPath (← findSysroot)
  let env ← importModules modules {}
  for name in names do
    unless env.contains name.toName do
      throw <| IO.userError s!"Unknown blueprint declaration: {name}"
  IO.println s!"Checked {names.length} declaration references in {modules.size} modules."
