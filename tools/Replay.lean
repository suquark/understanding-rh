import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Recheck the ordinary RH declarations in the Lean kernel. The base
environment contains only the external library imports. Project declarations
are inserted by Kernel.Environment.replay, independently of elaboration. -/
open Lean

def forbidden : Name := `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

def needed (roots : Array Name) (lookup : Name → Option ConstantInfo) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut queue := roots
  for root in roots do seen := seen.insert root
  let mut i := 0
  let mut bodies := 0
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    let some c := lookup n | throw <| IO.userError s!"no declaration {n}"
    let body := c.value? (allowOpaque := true)
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe dependency {n}"
    match c with
    | .axiomInfo _ =>
      if ![`Classical.choice,`Quot.sound,`propext].contains n then
        throw <| IO.userError s!"additional axiom {n}"
      IO.println s!"axiom {n}"
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      if body.isNone then throw <| IO.userError s!"missing body {n}"
      bodies := bodies+1
    | _ => pure ()
    for refs in [c.type.getUsedConstantsAsSet,(body.map Expr.getUsedConstantsAsSet).getD {}] do
      for a in refs.toList do
        if !seen.contains a then
          seen := seen.insert a
          queue := queue.push a
  IO.println s!"reachable {queue.size} bodies {bodies}"
  return queue

/-- As in LeanChecker, use the last (most private) part of each module. -/
def contents (mod : Name) : IO ModuleData := do
  let path ← findOLean mod
  let mut files := #[path]
  let server := OLeanLevel.server.adjustFileName path
  if ← server.pathExists then
    files := files.push server
    let priv := OLeanLevel.private.adjustFileName path
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError s!"no data {mod}" else
    return parts[parts.size - 1].1

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file :: mode :: other := args | throw <| IO.userError "Replay.lean MODULES (integer|union) [ROOTS]"
  let wanted := `ResidueGrowth.Grid.via_integer_test
  unless ["integer", "union"].contains mode do throw <| IO.userError "unknown mode"
  let mut extra : Std.HashSet String := {}
  if mode == "union" then
    let [list] := other | throw <| IO.userError "missing additional root list"
    for n in (← IO.FS.lines list) do extra := extra.insert n
    unless extra.size == 47 && !extra.contains wanted.toString do throw <| IO.userError "bad auxiliary roots"
  let extraNames := extra
  let mut project : NameSet := {}
  let modules := (← IO.FS.lines file).map String.toName
  for mod in modules do
    project := project.insert mod
  let mut seen : NameSet := {}
  let mut ext : Array Import := #[]
  let mut raw : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let data ← contents mod
    for imp in data.imports do
      if !project.contains imp.module && !seen.contains imp.module then
        seen := seen.insert imp.module
        ext := ext.push {module := imp.module}
    for c in data.constants do
      raw := raw.insert c.name c
  IO.println s!"project modules {modules.size}, external boundary {ext.size}"
  (← IO.getStdout).flush
  let rawMap := raw
  let localSet := project
  Lean.withImportModules ext {} fun libs => do
    for mod in libs.header.moduleNames do
      if localSet.contains mod then throw <| IO.userError s!"unexpected project import: {mod}"
    if libs.contains wanted then throw <| IO.userError "entry already present in libraries"
    let some (.thmInfo root) := rawMap[wanted]?
      | throw <| IO.userError "ordinary entry is missing or is not a theorem"
    unless root.type == mkConst `RiemannHypothesis do
      throw <| IO.userError s!"unexpected target {root.type}"
    let mut decls : Std.HashMap Name ConstantInfo := {}
    let mut skipped := 0
    for (n,c) in rawMap do
      if !libs.contains n then
        if c.isPartial || c.isUnsafe then skipped := skipped+1
        else decls := decls.insert n c
    let visit := fun n => libs.find? n <|> rawMap[n]?
    let mut roots := #[wanted]
    for (n, _) in rawMap do
      if extraNames.contains n.toString then roots := roots.push n
    unless roots.size == extraNames.size + 1 do throw <| IO.userError "root missing or ambiguous"
    if rawMap.contains forbidden || libs.contains forbidden then
      throw <| IO.userError "another RH entry was imported"
    for target in #[`ResidueGrowth.Grid.arithmetic_checks, `ResidueGrowth.Grid.integer_check_suffices,
        `ResidueGrowth.Grid.naturalTest, `ResidueGrowth.Ordinary.checked_from_tables,
        `ResidueGrowth.Ordinary.readings_for, `ExactPrice.Temperatures.Peak.certify,
          `Disk.PrimePoles.translated_bound, `Disk.nearest_of_wave, `Disk.rh_of_nearest,
          `Disk.primeGenerator, `Disk.prime_phase_samples, `Fractional.direct] do
      unless rawMap.contains target do throw <| IO.userError s!"missing local declaration {target}"
    IO.println s!"roots {roots.size}"
    let live ← needed roots visit
    if mode == "integer" then
      for target in #[`ResidueGrowth.Grid.arithmetic_checks, `ResidueGrowth.Grid.integer_check_suffices,
          `ResidueGrowth.Grid.naturalTest, `ResidueGrowth.Ordinary.checked_from_tables,
          `ResidueGrowth.Ordinary.readings_for, `ExactPrice.Temperatures.Peak.certify,
          `Disk.PrimePoles.translated_bound, `Disk.nearest_of_wave, `Disk.rh_of_nearest,
          `Disk.primeGenerator, `Disk.prime_phase_samples, `Fractional.direct] do
        unless live.contains target do throw <| IO.userError s!"bypassed declaration {target}"
      IO.println "checked the path through the tensor certificates and integer comparison"
    let mut localLive := 0
    for n in live do
      if !libs.contains n then localLive := localLive+1
    IO.println s!"reachable project declarations {localLive}, replay input {decls.size}, unreachable unsafe or partial entries {skipped}"
    (← IO.getStdout).flush
    let checked ← libs.toKernelEnv.replay decls
    for n in live do
      if (checked.find? n).isNone then throw <| IO.userError s!"not replayed: {n}"
    let some (.thmInfo ok) := checked.find? wanted
      | throw <| IO.userError "theorem did not survive replay"
    if ok.type != root.type || ok.value != root.value then
      throw <| IO.userError "theorem type or value changed"
    IO.println s!"kernel replay {wanted} : RiemannHypothesis"
    IO.println "EXIT 0"
