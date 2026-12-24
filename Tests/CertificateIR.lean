import Tests.Support.Payments
import RH.Prices.Places.Joint.PayerRows
import Lean.Compiler.IR

/-! Inspect executable dependencies of the joint solver, the verifier,
and the two uses of the integer mass. No tests are imported by a proof. -/
namespace ExactPrice.CertificateL1
open Lean Certified Certified.RationalRead ExactPrice.Issue ExactPrice.RationalOnly

set_option maxHeartbeats 10000000 in
run_cmd do
  let env ← getEnv
  if env.contains `Certified.RationalRead.squareMass then
    throwError "retired squareMass is still declared"
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  unless allowed[0]? == some "name" do throwError "bad external inventory"
  let mass := [``l1Mass, ``Int.natAbs]
  let budget := [``ExactPrice.budget, ``ExactPrice.total, ``Lin.log, ``Amount.ofNat]
  let common := mass ++ budget ++ [``Issue.tag, ``Issue.Panel.test, ``Issue.series,
    ``Certificate.keys, ``Certificate.system, ``RationalOnly.equal, ``Amount.le]
  let search := [``Certificate.issue, ``ExactPrice.Test.run, ``ExactPrice.Test.search, ``ExactPrice.solve]
  let roots : List (Name × Nat × List Name) :=
    [(``l1Mass, 1, [``Int.natAbs]), (``ExactPrice.budget, 6, budget),
     (``Issue.tag, 1, mass), (``Panel.test, 1, mass ++ budget),
     (``Certificate.issue, 1, common ++ search),
     (``Certificate.check, 2, common ++ [``Certificate.passes, ``Lin.calcAt]),
     (``Payments.solve, 1, common ++ search ++ [``Payments.augment]),
     (``Certificate.answer, 3, common)]
  let mut used : NameSet := {}
  let mut all : NameSet := {}
  for (root,arity,required) in roots do
    let some decl := IR.findEnvDecl env root | throwError "missing IR for {root}"
    let data := (decl.params.filter (·.ty != .erased)).size
    unless data == arity do throwError "unexpected input count for {root}: {data}"
    let mut seen : NameSet := ({} : NameSet).insert root
    let mut todo := #[root]
    let mut next := 0
    while next < todo.size do
      let n := todo[next]!
      next := next + 1
      all := all.insert n
      if [`Classical,`Real,`Certified.RationalRead.squareMass].any (·.isPrefixOf n) then
        throwError "forbidden dependency in {root}: {n}"
      let some d := IR.findEnvDecl env n | throwError "missing IR in {root}: {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid IR dependency in {root}: {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external in {root}: {n}"
        used := used.insert n
      | _ => _root_.Pure.pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    for dep in required do
      unless todo.any dep.isPrefixOf do throwError "missing dependency in {root}: {dep}"
    if root == ``l1Mass && todo.any (`Nat.pow).isPrefixOf then
      throwError "computing the entry sum unexpectedly uses a power"
    if [``Certificate.check, ``Certificate.answer].contains root then
      for dep in search do
        if todo.any dep.isPrefixOf then throwError "{root} calls the solver via {dep}"
    logInfo m!"{root} reaches {seen.size} IR declarations with {data} input(s)"
  logInfo m!"{roots.length} roots reach {all.size} distinct IR declarations and {used.size} listed externals"
end ExactPrice.CertificateL1
