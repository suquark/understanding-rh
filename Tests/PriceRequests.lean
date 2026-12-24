import RH.Prices.Program.H17Board
import Lean.Util.FoldConsts

open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.FiniteRows
open Ledger.Docket.HeightRows
open Certified.Kit.LocalSheet.Coupling

#print axioms Certified.Kit.LocalSheet.Coupling.minimum_exists
#print axioms Certified.Kit.LocalSheet.Coupling.Minimum.reject
#print axioms Certified.Kit.LocalSheet.Coupling.paper_at
#print axioms Certified.Kit.LocalSheet.Coupling.paper_live
#print axioms Certified.Watch.paper_live
#print axioms Plan.paper_wall
#print axioms Depth.same
#print axioms Depth.payment

set_option maxHeartbeats 64000000 in
run_cmd do
  let env ← getEnv
  for name in [`Certified.Kit.LocalSheet.Coupling.select,`Certified.Kit.LocalSheet.Coupling.costs,
      `Certified.Kit.LocalSheet.Coupling.Stable, `Certified.Kit.LocalSheet.Coupling.Stable.certify,
      `Certified.Kit.LocalSheet.Coupling.Stable.remote_cap,`Certified.Kit.LocalSheet.Coupling.choose_stable,
      `Certified.Kit.LocalSheet.Coupling.stages, `Certified.Kit.LocalSheet.Coupling.target,
      `Certified.Kit.LocalSheet.Coupling.denominator, `Certified.Kit.LocalSheet.Coupling.paper_le,
      `Certified.Kit.LocalSheet.Forces,`Certified.Kit.LocalSheet.raise_price,
      `Certified.Kit.LocalSheet.Coupling.byTotal, `Certified.Kit.LocalSheet.Coupling.byTotal_live,
      `Certified.Kit.LocalSheet.Coupling.byTotal_at, `Certified.Kit.LocalSheet.Coupling.total_below,
      `Certified.Kit.LocalSheet.Coupling.total_below_eps, `Certified.Kit.LocalSheet.Coupling.basic_exclude,
      `FiniteStock.WireGrid.basic_supply, `FiniteStock.WireGrid.basic_menu, `FiniteStock.WireGrid.paid_single,
      `Certified.Kit.bundle,`Certified.Query.Y,`Certified.Query.y] do
    if env.contains name then throwError "retired declaration still imported {name}"
  for m in env.header.modules do
    if [`RH.Prices.WireGrid.Transfer.WireTotalBelow, `RH.Prices.WireGrid.Words.WireBasicMenu].contains m.module then
      throwError "retired module still imported {m.module}"
  let mut pending := #[``Depth.payment,``Certified.Watch.paper_live]
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some entry := env.find? name | throwError "unavailable declaration {name}"
    if entry.isPartial || entry.isUnsafe then throwError "not a total safe declaration {name}"
    match entry with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throwError "unexpected axiom {name}"
      axioms := axioms.insert name
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      if (entry.value? (allowOpaque := true)).isNone then throwError "missing body {name}"
    | _ => _root_.Pure.pure ()
    for dep in entry.getUsedConstantsAsSet.toList do
      unless seen.contains dep do pending := pending.push dep
  for name in [``paper, ``paper_at, ``Minimum, ``Minimum.reject, ``Compatible, ``Holds,
      ``grid, ``grid_iff, ``minimum_exists,
      ``bounded,
      ``live,
      ``positive,
      ``paper_live,
      ``WireCharge.Single.exclude, ``FiniteStock.Flow.single,
      ``FiniteStock.Flow.single_cap, ``blocked, ``FiniteStock.Flow.issue,
      ``FiniteStock.Flow.grid_checked, ``FiniteStock.Flow.Frame.valid,
      ``FiniteStock.Shifts.offer,
      ``FiniteStock.Shifts.select,
      ``FiniteStock.Shifts.Chart.one_shift,
      ``FiniteStock.Shifts.Ticket.direct_funded,
      ``FiniteStock.Shifts.Second.Cable.stitch,
      ``FiniteStock.Shifts.Second.Cable.linked,
      ``FiniteStock.Shifts.Second.Cable.read,
      ``FiniteStock.Shifts.Second.power_table,
      ``FiniteStock.Shifts.Second.excludes,
      ``FiniteStock.Shifts.Second.Cable.cost,
      ``FiniteStock.Direct.applyOrder, ``FiniteStock.Direct.redeem, ``FiniteStock.Direct.purchase,
      ``Plan.paper_wall,
      ``Plan.height,
      ``Depth.alternatives,
      ``Depth.same] do
    unless seen.contains name do throwError "not reached {name}"
  for name in [`RiemannHypothesis,`sorryAx,`RampSingleBand.checked,`RampSingleBand.checked_at,
      `Disk.Binary.IntegerCriterion,`UniformDigits.Whole.checked_at,
      `FiniteStock.buy,`FiniteStock.of_stage,`FiniteStock.WireOrder.apply,
      `FiniteStock.Shifts.Second.mean,`FiniteStock.Shifts.Second.purchase] do
    if seen.contains name then throwError "unexpected dependency {name}"
  logInfo m!"audited {seen.size} declarations including libraries, axioms {axioms.toList}"
