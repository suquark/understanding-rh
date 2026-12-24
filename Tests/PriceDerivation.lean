import RH.Prices.Program.H17Cover
import Lean.Util.FoldConsts
import Lean.Compiler.IR

/-! Verify the complete proof body from the unconditional price theorem, and inspect the input and terminal size calculators.
This file is not imported by the mathematical development. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open Ledger.Docket.HeightRows
open Certified.Kit.LocalSheet.Coupling
open Lean

#print axioms Depth.cover
#print axioms Plan.paper_wall
#print axioms WireCharge.Single.exclude
#print axioms FiniteStock.Flow.single
#print axioms FiniteStock.Flow.Frame.valid
#print axioms FiniteStock.Shifts.Chart.refuse
#print axioms FiniteStock.Shifts.Ticket.direct_funded
#print axioms FiniteStock.Direct.applyOrder
#print axioms FiniteStock.Direct.redeem
#print axioms FiniteStock.Flow.Test.pack
#print axioms Certified.Kit.LocalSheet.Coupling.blocked

example {K : Subfield ℂ} [NumberField K] [Arith.PrimeBase K]  :
    PanelFunded (ShortFit.allowedKit K) := Depth.cover

-- Three cells along each coordinate and four ordered pairs.
open FiniteStock.Shifts.Second in
example : Fintype.card (Cell Bool 2) = 81 := by
  simp [Cell,FiniteStock.Shifts.Slots,FiniteStock.Shifts.Index,Fintype.card_prod]

example {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hp : 0 ≤ h) :
    h/2+(m:ℝ)*(3*(h/2)) ≤ 3*m*h := by
  have b : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hp,mul_le_mul_of_nonneg_right b hp]

set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let roots := [``Depth.cover, ``paper_live]
  let required := [``Depth.payment, ``Depth.same, ``Plan.height, ``Plan.paper_wall,
    ``paper, ``paper_at, ``minimum_exists, ``Minimum.reject, ``Holds, ``Compatible, ``grid,
    ``power, ``blocked, ``WireCharge.Single.exclude,
    ``Depth.LeafCut.prices, ``Depth.LeafCut.fits, ``Depth.LeafCut.bundle, ``WireTicket.quotes,
    ``GradedSum.norm, ``GradedSum.collect, ``GradedSum.step, ``term_count,
    ``WireTicket.Sale.table, ``WireTicket.Sale.map, ``WireTicket.Sale.mono,
    ``FiniteStock.Direct.sale_tap, ``FiniteStock.Direct.Funded, ``FiniteStock.Direct.coefficient,
    ``FiniteStock.Direct.of_bit, ``FiniteStock.Direct.of_reserve, ``Derives.grid, ``Derives.check,
    ``FiniteStock.Flow.single, ``FiniteStock.Flow.single_cap,
    ``FiniteStock.Flow.grid_checked, ``FiniteStock.Flow.Frame.valid, ``FiniteStock.Flow.issue,
    ``FiniteStock.Flow.recover,
    ``FiniteStock.Flow.thresholds,
    ``FiniteStock.Flow.Test.pack,
    ``FiniteStock.Flow.Test.passes,
    ``FiniteStock.Flow.Test.Reject,
    ``FiniteStock.Flow.unpack,
    ``FiniteStock.Direct.Funded.finish,
    ``FiniteStock.Far.ends,
    ``FiniteStock.Direct.applyOrder,
    ``FiniteStock.Shifts.offer,
    ``FiniteStock.Shifts.prepare,
    ``FiniteStock.Shifts.select,
    ``FiniteStock.Shifts.enlarge,
    ``FiniteStock.Shifts.slack,
    ``FiniteStock.Shifts.realize_diameter,
    ``FiniteStock.Shifts.Ticket.fixed_read,
    ``FiniteStock.Direct.letter,
    ``FiniteStock.Shifts.Ticket.direct_funded,
    ``FiniteStock.Shifts.Chart.inputs,
    ``FiniteStock.Shifts.Chart.one_shift,
    ``FiniteStock.Shifts.Chart.menu,
    ``FiniteStock.Shifts.Chart.spokes,
    ``FiniteStock.Shifts.Chart.refuse,
    ``FiniteStock.Shifts.Chart.rejection,
    ``FiniteStock.Shifts.common,
    ``FiniteStock.Shifts.line,
    ``FiniteStock.Shifts.last_sum,
    ``FiniteStock.Shifts.Second.choose_quotes,
    ``FiniteStock.Shifts.Second.power_table,
    ``FiniteStock.Shifts.Second.excludes,
    ``FiniteStock.Shifts.Second.produce,
    ``FiniteStock.Shifts.Second.Supply.relocate,
    ``FiniteStock.Shifts.Second.Cable.packs,
    ``FiniteStock.Shifts.Second.Arms.bill,
    ``FiniteStock.Shifts.Second.Cable.read,``FiniteStock.Shifts.Second.Cable.active,
    ``FiniteStock.Shifts.Second.Cable.idle,``FiniteStock.Shifts.Second.Cable.stitch,
    ``FiniteStock.Shifts.Second.Cable.linked,``FiniteStock.Shifts.Second.Cable.restrict_net,
    ``FiniteStock.Shifts.Second.Cable.column_swap,``FiniteStock.Shifts.Second.Cable.weave,
    ``FiniteStock.Shifts.Second.chain,``FiniteStock.Shifts.Second.Cable.cost,
    ``FiniteStock.Shifts.Second.Cable.plugs_cost,``FiniteStock.Shifts.Second.Cable.capacity,
    ``FiniteStock.Shifts.Second.enough,``FiniteStock.Direct.funded_print,
    ``FiniteStock.Direct.admitted,``FiniteStock.Direct.purchase,``FiniteStock.Direct.redeem,
    ``FiniteStock.Direct.root,``FiniteStock.Direct.root_order,``FiniteStock.Direct.prod_pack,
    ``FiniteStock.Direct.active_columns,``FiniteStock.Direct.TermFee.join,
    ``ShortFit.Direct.first_table, ``ShortFit.Direct.finish]
  let retired := [`OAI.NumberTheory.Transcendence.Tensor.Layout.ZRes,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.ZRes,
    `FiniteStock.WireGrid.grid_ZRes, `FiniteStock.WireGrid.sides_ZRes,
    `FiniteStock.WireGrid.res_of_ZRes, `FiniteStock.WireGrid.repeat_tags, `FiniteStock.WireGrid.table,
    `WireUpper.Sufficient, `WireUpper.one_grid, `WireUpper.power_grid,
    `WireUpper.excludes, `WireUpper.scaled_geometric, `WireUpper.basic_shift,
    `FiniteStock.Flow.ends, `FiniteStock.Flow.join_ends, `FiniteStock.Flow.repeated,
    `FiniteStock.Flow.result, `FiniteStock.Flow.pulled, `FiniteStock.Offset.menu,
    `WireTicket.Code, `WireTicket.Proof, `WireTicket.Placement,
    `WireCharge.Paid, `FiniteStock.RowBill, `FiniteStock.quote_rows, `FiniteStock.scaffold,
    `FiniteStock.tile_product, `WireUpper.Written, `FiniteStock.Flow.of_paid,
    `WireCharge.Transfer, `WireCharge.Transfer.exclude, `WireCharge.scaled_out,
    `WireCharge.keep_old, `WireCharge.reprice, `WireStock.programs, `WireStock.grid_paid,
    `FiniteStock.WireOrder.from_charges, `FiniteStock.WireOrder.from_grid, `WireUpper.excludes_rational,
    `WireTicket.collect, `WireTicket.Proof.copies, `WireTicket.Proof.reserve, `WireCharge.robust,
    `FiniteStock.WireGrid.basic_ready, `FiniteStock.WireFirst.refutes, `WireUpper.table,
    `Certified.Kit.LocalSheet.Coupling.reprice_basic, `Certified.Kit.LocalSheet.Coupling.reprice_le,
    `Certified.Kit.LocalSheet.Coupling.Card, `Certified.Kit.LocalSheet.Coupling.issue,
    `Certified.Kit.LocalSheet.Coupling.common_bounds, `Certified.Kit.LocalSheet.Coupling.fixed_request,
    `Certified.Kit.LocalSheet.Coupling.exclusion_room, `Certified.Kit.LocalSheet.Coupling.exclusion_test,
    `Certified.ConditionalTest.lower, `Certified.Numeric.Trial.conditional_refused,
    `Certified.Kit.LocalSheet.Coupling.byTotal, `Certified.Kit.LocalSheet.Coupling.byTotal_at,
    `Certified.Kit.LocalSheet.Coupling.byTotal_live, `Certified.Kit.LocalSheet.Coupling.total_below_eps,
    `Certified.Kit.LocalSheet.Coupling.total_below, `Certified.Kit.LocalSheet.Coupling.basic_exclude,
    `FiniteStock.WireGrid.basic_supply, `FiniteStock.WireGrid.basic_menu, `FiniteStock.WireGrid.paid_single,
    `RampSingleBand.checked_at, `RampSingleBand.checked, `Disk.Binary.IntegerCriterion,
    `Certified.Numeric.Trial.conditional_lower, `FiniteStock.CubeCell.lower, `FiniteStock.CubeDevice.lower,
    `FiniteStock.feed, `Certified.Query, `Certified.ConditionalTest, `RiemannHypothesis, `sorryAx,
    `FiniteStock.buy, `FiniteStock.of_stage, `FiniteStock.Shifts.Second.mean,
    `FiniteStock.Shifts.Second.purchase, `WireStock.normalize]
  for (parent,children) in [
      (``Plan.paper_wall, [``paper_at, ``Plan.height]),
      (``WireCharge.Single.exclude,[``WireTicket.Sale.table,``WireTicket.live,``Certified.FiniteInput.tax_iff,``row_product_zero]),
      (``FiniteStock.Flow.single,[``FiniteStock.Flow.single_cap,``WireTicket.Sale.mono]),
      (``FiniteStock.Direct.letter,[``FiniteStock.Direct.sale_tap,``FiniteStock.Direct.of_reserve,``FiniteStock.Direct.of_bit]),
      (``FiniteStock.Direct.sale_tap,[``FiniteStock.Direct.coefficient,``Basis.graded]),
      (``FiniteStock.Flow.single_cap,[``FiniteStock.Flow.issue,``FiniteStock.Shifts.offer,``FiniteStock.Shifts.Second.produce]),
      (``FiniteStock.Shifts.offer,[``FiniteStock.Shifts.enlarge,``FiniteStock.Shifts.select,``FiniteStock.Shifts.choose_scale]),
      (``FiniteStock.Flow.issue,[``FiniteStock.Flow.grid_checked,``FiniteStock.Flow.Frame.mk]),
      (``FiniteStock.Flow.Frame.valid,[``FiniteStock.Shifts.Ticket.direct_funded,``FiniteStock.Shifts.Second.Cable.capacity,
         ``FiniteStock.Direct.applyOrder, ``FiniteStock.Shifts.Second.Cable.stitch_map,``FiniteStock.Shifts.Second.Supply.relocate,
         ``FiniteStock.Shifts.Second.Cable.packs, ``FiniteStock.Shifts.Second.Cable.cost, ``FiniteStock.Shifts.Second.Cable.read]),
      (``FiniteStock.Shifts.Chart.refuse,[``FiniteStock.Shifts.Chart.one_shift,``FiniteStock.Shifts.Chart.inputs]),
      (``FiniteStock.Shifts.Ticket.direct_funded,[``FiniteStock.Shifts.Chart.menu,``FiniteStock.Direct.letter,``FiniteStock.Direct.word]),
      (``FiniteStock.Shifts.Second.Cable.read,[``FiniteStock.Shifts.Second.Cable.active,``FiniteStock.Shifts.Second.Cable.idle]),
      (``FiniteStock.Shifts.Second.Cable.capacity,[``FiniteStock.Shifts.Second.enough]),
      (``FiniteStock.Direct.applyOrder,[``FiniteStock.Direct.redeem, ``FiniteStock.Direct.funded_print,
        ``FiniteStock.Direct.Funded.finish,``ShortFit.Direct.first_table,``ShortFit.Direct.finish]),
      (``FiniteStock.Direct.redeem,[``FiniteStock.Direct.purchase,``FiniteStock.Direct.select_column]),
      (``FiniteStock.Direct.purchase,[``FiniteStock.Direct.prod_pack,``FiniteStock.Direct.root_order])] do
    let some info := env.find? parent | throwError "missing parent {parent}"
    let some body := info.value? (allowOpaque := true) | throwError "no body for {parent}"
    let direct := body.getUsedConstantsAsSet
    for child in children do
      unless direct.contains child do throwError "missing direct dependency {parent} → {child}"
  let mut pending := roots.toArray
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing declaration {n}"
    if info.isPartial || info.isUnsafe then throwError "unsafe or partial declaration {n}"
    match info with
    | .axiomInfo _ =>
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "unexpected axiom {n}"
      ax := ax.insert n
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      if (info.value? (allowOpaque := true)).isNone then throwError "no body {n}"
    | _ => pure ()
    for dep in info.getUsedConstantsAsSet.toList do
      unless seen.contains dep do pending := pending.push dep
  for name in required do
    unless seen.contains name do throwError "missing expected reference {name}"
  for name in retired do
    if seen.contains name then throwError "old route reachable through {name}"
  logInfo m!"{seen.size} declarations. {required.length} required. {retired.length} excluded. Axioms {ax.toList}."

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  let mut todo := #[``FiniteStock.Shifts.inputLength, ``FiniteStock.Shifts.Second.terminalIndex]
  let mut seen : NameSet := {}
  let mut ext : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := IR.findEnvDecl env n | throwError "no IR declaration {n}"
    if d.getInfo.sorryDep?.isSome then throwError "invalid IR declaration {n}"
    if [`Classical.choice,`Real].any (·.isPrefixOf n) then throwError "unavailable computation {n}"
    match d with
    | .extern .. =>
      unless allowed.contains n.toString do throwError "external not on the list of allowed externals {n}"
      ext := ext.insert n
    | _ => pure ()
    for dep in IR.collectUsedDecls env [d] do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"Input and side calculators reaches {seen.size} IR declarations and {ext.size} listed externals."
