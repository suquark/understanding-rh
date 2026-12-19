import Lean.CoreM
import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Write declarations, source ranges, and direct edges in the compiled project.
    Never infer logical dependencies by scanning text. This program is outside
    the mathematical library. It expects the names of the local modules. -/

open Lean
namespace ProjectIndex

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

def spans (env : Environment) (name : Name) : String :=
  let r := declRangeExt.find? (level := .exported) env name <|>
    declRangeExt.find? (level := .server) env name
  match r with
  | none => "-"
  | some d =>
    let a := d.range
    let b := d.selectionRange
    s!"{a.pos.line},{a.pos.column},{a.endPos.line},{a.endPos.column},{b.pos.line},{b.pos.column},{b.endPos.line},{b.endPos.column}"

def render (s : NameSet) : String :=
  String.intercalate " " (s.toList.map Name.toString)

def emit (env : Environment) (mods : NameSet) (p : String) : IO Unit := do
  let out ← IO.FS.Handle.mk (p ++ ".tsv") .write
  let ref ← IO.FS.Handle.mk (p ++ "-imports.tsv") .write
  let mut total := 0
  let mut located := 0
  let mut files := 0
  for h : i in [:env.header.modules.size] do
    let mod := env.header.modules[i].module
    let data := env.header.moduleData[i]!
    ref.putStrLn s!"{mod}\t{mods.contains mod}\t{data.isModule}\t{String.intercalate " " <| data.imports.toList.map (·.module.toString)}"
    if !mods.contains mod then continue
    files := files + 1
    for c in data.constants do
      let n := c.name
      let owner := (env.getModuleIdxFor? n).map (fun k => env.header.moduleNames[k.toNat]!)
      let loc := spans env n
      if loc != "-" then located := located+1
      let body := c.value? (allowOpaque := true)
      let value := (body.map (fun e => toString e.hash)).getD "-"
      let deps := render c.type.getUsedConstantsAsSet
      let children := (body.map (fun e => render e.getUsedConstantsAsSet)).getD ""
      out.putStrLn s!"{mod}\t{owner.getD .anonymous}\t{n}\t{kind c}\t{loc}\t{c.isUnsafe || c.isPartial}\t{c.type.hash}\t{value}\t{deps}\t{children}"
      total := total+1
  IO.println s!"modules {files} declarations {total} with ranges {located}"

end ProjectIndex

unsafe def main (args : List String) : IO Unit := do
  let [src,out] := args | throw <| IO.userError "usage: Declarations.lean modules.txt outputPrefix"
  initSearchPath (← findSysroot)
  let names := (← IO.FS.lines src).map String.toName
  let mut mods : NameSet := {}
  for m in names do mods := mods.insert m
  let imports : Array Import := names.map fun m => {module := m,importAll := true}
  Lean.withImportModules imports {} fun env => ProjectIndex.emit env mods out
