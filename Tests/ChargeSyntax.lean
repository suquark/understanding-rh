import RH.Prices.WireGrid.Data.WireSale
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/- This audit deliberately imports no interpretation. Follow project
declarations through their types and bodies, including finite inputs.
The external mathlib and Lean modules predate this project's declarations. -/
open Lean

set_option maxHeartbeats 9000000 in
run_cmd do
  let env ← getEnv
  let rules := #[``WireTicket.Sale.table]
  let wrappers := #[``WireTicket.Sale,``WireTicket.Sale.map,``WireTicket.Sale.mono,
    ``WireTicket.quotes,``WireTicket.entry,``WireTicket.realFees,``WireTicket.shifted]
  let pfx := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
  let banned := #[`Cert,`Cert.sound,`CertifiedOrder,`CertifiedSpan,`Ready,`BlockTests,`aggregate,`Menu.R,`Menu.Allowed,
    `Menu.Trade,`tx_sum,`Derives.check,`Derives,`Cert.of_sound].map (pfx ++ ·)
  for n in #[pfx ++ `Derives,pfx ++ `Cert,`WireCharge.Paid,
      `WireTicket.Code,`WireTicket.Proof,`FiniteStock.Flow.of_sale,`FiniteStock.Bill,
      `FiniteStock.Direct.sale_tap,`FiniteStock.Direct.Bill,`FiniteStock.Direct.Affordable] do
    if env.contains n then throwError "unexpected frontend import {n}"
  for r in rules do
    unless (env.find? r).any (fun x => x matches .ctorInfo _) do
      throwError "payment rule is not a constructor: {r}"
  let some (.inductInfo info) := env.find? ``WireTicket.Sale
    | throwError "missing sale"
  unless info.ctors.toArray == rules do throwError "wrong list of rules"
  for roots in #[rules, wrappers] do
    let mut todo := roots
    let mut seen : NameSet := {}
    let mut localCount : Nat := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if banned.contains n || n == `sorryAx || n == `WireCharge.Paid ||
          n.toString.endsWith ".of_sound" then throwError "forbidden dependency {n}"
      let some c := env.find? n | throwError "unresolved dependency {n}"
      if let some i := env.getModuleIdxFor? n then
        let source := env.header.moduleNames[i.toNat]!
        unless ["RH.","Cube","Wire"].any (fun p => source.toString.startsWith p) do
          continue
      localCount := localCount + 1
      if c.isPartial || c.isUnsafe then throwError "non-total {n}"
      for u in c.getUsedConstantsAsSet.toList do
        unless seen.contains u do todo := todo.push u
    for n in roots do
      for a in ← Lean.collectAxioms n do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {n}"
    logInfo m!"{roots.size} roots, {localCount} project declarations, no forbidden dependencies"
  logInfo "No Derives, Cert, Paid or semantic bridge in frontend imports."

#print axioms WireTicket.Sale.table
#print axioms WireTicket.Sale.map
#print axioms WireTicket.Sale.mono
