import Lean

/-! Locate complete source commands even when several declarations belong to a
single structure. An unresolved syntax error must fail the audit. -/
open Lean

def showCmd (o : IO.FS.Handle) (m : String) (ic : Parser.InputContext) (s : Syntax) : IO Unit := do
  let some a := s.getPos? | return
  let some b := s.getTailPos? | return
  let x := ic.fileMap.toPosition a
  let y := ic.fileMap.toPosition b
  let mut tag := s.getKind
  let mut core := s
  if s.getKind == `Lean.Parser.Command.declaration then
    tag := (s[1]).getKind
    core := s[1]
  let nm := (core[1][0]).getId.toString
  o.putStrLn s!"{m}	{x.line}	{x.column}	{y.line}	{y.column}	{tag}	{nm}"

def walk (env : Environment) (o : IO.FS.Handle) (m : String) : IO Nat := do
  let path := (m.replace "." "/") ++ ".lean"
  let ic := Parser.mkInputContext (← IO.FS.readFile path) path
  let ctx := { env := env, options := {} : Parser.ParserModuleContext }
  let (h,st,msg) ← Parser.parseHeader ic
  showCmd o m ic h.raw
  let mut state := st
  let mut errors := msg
  let mut count := 0
  repeat
    let (cmd,ns,ms) := Parser.parseCommand ic ctx state errors
    state := ns
    errors := ms
    if Parser.isTerminalCommand cmd then break
    showCmd o m ic cmd
    count := count+1
  if errors.hasErrors then
    IO.println s!"{m} {count} issues {errors.toList.length}"
    for e in errors.toList.take 1 do
      IO.println (← e.toString)
    return 1
  return 0

unsafe def main (args : List String) : IO Unit := do
  let [src,out] := args | throw <| IO.userError "modules and output"
  initSearchPath (← findSysroot)
  let names := ← IO.FS.lines src
  let deps : Array Import := names.map fun m => {module := m.toName,importAll := true}
  enableInitializersExecution
  let env ← importModules deps {} (loadExts := true)
  let mut env := env
  for word in ["WithZero","NNReal","ENNReal","BigOperators","Finset","Classical","Topology","Filter","MeasureTheory","InnerProductSpace","RealInnerProductSpace","Pointwise"] do
    for ext in (← scopedEnvExtensionsRef.get) do
      env := ext.activateScoped env word.toName
  let o ← IO.FS.Handle.mk out .write
  let mut bad := 0
  for m in names do
    bad := bad + (← walk env o m)
  o.flush
  if bad != 0 then throw <| IO.userError s!"Could not parse {bad} modules"
  IO.println s!"Parsed all {names.size} modules"
