import Supplement.Sector.TicketRates
import Lean.Compiler.NoncomputableAttr
import Lean.Compiler.IR.EmitUtil
import Lean.Util.FoldConsts

/- Run from the project root after building TicketRates. This test only
   reads the compiled declarations and inventory/externals.tsv. -/
open Lean TicketInput.Program

/- Inspect only the reachable run-time programs, after proof erasure.
   The winner and the replay of the elimination steps are separate consumers. -/
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  let mut union : NameSet := {}
  let mut external : NameSet := {}
  for (root,arity) in [(``runAt,5), (``search,3), (``passes,4), (``TicketLower.winner,6),
      (``selected,3), (``TicketLower.readSteps,2), (``ExactPrice.RationalOnly.Certificate.check,2),
      (``runAtScale,5), (``searchAt,4), (``passesAt,5), (``selectedAt,4), (``minimumA,3)] do
    let some base := IR.findEnvDecl env root | throwError "no code for {root}"
    let args := base.params.filter (·.ty != .erased)
    if args.size != arity then throwError "{root} has {args.size} run-time parameters, expected {arity}"
    let mut pending := #[root]
    let mut seen : NameSet := {}
    let mut used : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      union := union.insert n
      let parts := n.toString.splitOn "."
      if ["Classical","Real","Complex","MvPolynomial","MvPowerSeries","Float","Float32",
          "Quot","Quotient","castReal","sorryAx"].any parts.contains then
        throwError "unexpected numerical dependency {root} → {n}"
      -- The rational price program may use Nat.factorizationEquiv. In the
      -- digit computation there must be no call back to Finsupp.
      if parts.contains "Finsupp" && parts.contains "TicketInput" then
        throwError "unexpected finitely supported map {root} → {n}"
      if Lean.isNoncomputable env n then throwError "marked noncomputable: {root} → {n}"
      let some decl := IR.findEnvDecl env n | throwError "missing IR {root} → {n}"
      if decl.getInfo.sorryDep?.isSome then throwError "invalid IR {root} → {n}"
      match decl with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external {root} → {n}"
        used := used.insert n
        external := external.insert n
      | _ => pure ()
      for m in IR.collectUsedDecls env [decl] do
        unless seen.contains m do pending := pending.push m
    -- Also inspect specialized IR, where the original name follows ._at_.
    let reaches := fun (stem : Name) => seen.toList.any fun n =>
      ("." ++ n.toString ++ ".").contains ("." ++ stem.toString ++ ".")
    let scan := [`TicketInput.Program.original, `TicketInput.Program.pages, `TicketInput.Program.sector,
      `TicketInput.Program.signal, `TicketLower.scan, `TicketLower.keep, `TicketLower.hasOdd,
      `TicketInput.issueSector, `TicketInput.Placed.code, `TicketInput.coeff, `TicketInput.entry,
      `Nat.fast_choose, `Int.multichoose, `Ring.choose,
      `TicketAmounts.cells, `TicketAmounts.number, `TicketAmounts.Shape.retained, `TicketAmounts.referenceTotal, `TicketInput.price, `TicketAmounts.basePrice, `TicketAmounts.profile,
      `TicketInput.observations, `TicketInput.RationalView.block, `TicketInput.RationalView.physical,
      `UniformDigits.Whole.splitHeight, `UniformDigits.Whole.rightLabel,
      `UniformDigits.Whole.dividend, `UniformDigits.Whole.k, `UniformDigits.Whole.y,
      `UniformDigits.Weight.Program.run, `TicketLower.checkAt, `ExactPrice.RationalOnly.prefixAt,
      `ExactPrice.RationalOnly.Certificate.issue, `ExactPrice.RationalOnly.exclude,
      `TicketAmounts.denominator, `TicketAmounts.A, `TicketAmounts.u]
    let baseData := [`RampWindow.Wide.spacing, `Disk.Binary.Intervals.gridTable,
      `Disk.Binary.input, `UniformDigits.OnePeriod.block]
    let report := [`TicketLower.first, `TicketLower.report, `TicketLower.projected]
    let choose := [`TicketInput.Program.searchAt, `TicketInput.Program.numbered, `TicketLower.namedScan,
      `TicketLower.pick, `ExactPrice.RationalOnly.Certificate.answer]
    let required := if root == ``selected then [``search] ++ scan ++ baseData ++ report ++ choose else
      if root == ``selectedAt then scan ++ baseData ++ report ++ choose else
      if root == ``search || root == ``searchAt then scan ++ baseData ++ report else
      if root == ``passes || root == ``passesAt then scan ++ baseData else
      if root == ``runAt || root == ``runAtScale then scan else
      if root == ``minimumA then [`TicketAmounts.denominator, `TicketAmounts.cap] ++ baseData else
      if root == ``TicketLower.winner then [`ExactPrice.RationalOnly.Certificate.answer, `ExactPrice.Amount.le] else
      if root == ``TicketLower.readSteps then [`TicketLower.replay, `ExactPrice.solve] else
      [`ExactPrice.RationalOnly.Certificate.passes, `ExactPrice.Amount.le]
    for old in [`TicketAmounts.rebate, `TicketAmounts.Shape.factor, `UniformDigits.Whole.C, `UniformDigits.Whole.combine,
        `UniformDigits.Whole.reduceLabels] do
      if reaches old then throwError "{root} uses a retired calculation {old}"
    for name in required do
      unless reaches name do throwError "{root} does not reach {name}"
    logInfo m!"{root}: {args.size} data inputs, {seen.size} IR entries, {used.size} external, {required.length} positive checks"
  logInfo m!"IR union: {union.size} entries, {external.size} allowed externals {external.toList}"

#print axioms TicketAmounts.A_zero
#print axioms TicketAmounts.A_exact
#print axioms TicketAmounts.above
#print axioms TicketInput.Program.original_ok
#print axioms TicketInput.Program.succeeds
#print axioms TicketInput.Program.finishes
#print axioms TicketInput.Program.search_ok
#print axioms TicketInput.Program.all_solutions
#print axioms TicketInput.Program.selected_ok
#print axioms TicketInput.Program.every_rate
#print axioms TicketInput.Program.genuine
#print axioms TicketInput.Program.selected_rate

/- Inspect types and bodies of project and library dependencies. Reject a
   missing declaration, an unavailable proof, an unsafe declaration, or an
   appeal to the final arithmetic conclusions or the upper-bound branch. -/
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut bodies : Nat := 0
  let forbidden := [`RiemannHypothesis, `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,
    `RampSingleBand.checked, `RampSingleBand.checked_at, `RampSingleBand.from_binary_tables,
    `Disk.Binary.rh_of_integer, `Disk.Binary.ordinary_prime_bins, `Disk.Binary.shifted_prime_bins,
    `Disk.Binary.IntegerCriterion, `Disk.Binary.Arithmetic, `Disk.Binary.integerCriterion_iff,
    `UniformDigits.Whole.checked_at, `UniformDigits.Whole.End.Simple.no_initial,
    `UniformDigits.Whole.End.Single.no_initial, `RampSingleBand.install_binomial,
    `UniformDigits.BinomialRead.incompatible, `UniformDigits.BinomialRead.pay_bit, `ArcCost.Balanced.bits, `UniformDigits.BinomialRead.low_list,
    `RampSingleBand.install_direct, `RampWindow.Wide.gap_initial,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Poly.low_list,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Poly.incompatible]
  -- The first root concerns the one printed solution. The second concerns
  -- all solutions and may choose a different member for each one.
  for root in [``selected_rate, ``every_rate, ``original_ok, ``TicketAmounts.above,
      ``TicketAmounts.A_zero, ``TicketAmounts.A_exact] do
    let mut pending := #[root]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      if forbidden.contains n then throwError "forbidden endpoint {n}"
      let some decl := env.find? n | throwError "missing proof or definition {n}"
      if decl.isPartial || decl.isUnsafe then throwError "unsafe or partial {n}"
      let body := decl.value? (allowOpaque := true)
      match decl with
      | .axiomInfo _ =>
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "unexpected axiom {n}"
        used := used.insert n
      | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
        if body.isNone then throwError "unavailable body {n}"
        bodies := bodies + 1
      | _ => pure ()
      for refs in [decl.type.getUsedConstantsAsSet, (body.map Expr.getUsedConstantsAsSet).getD {}] do
        for m in refs.toList do
          unless seen.contains m do pending := pending.push m
    let common := [``TicketInput.Program.succeeds, ``TicketInput.Program.finishes,
      ``TicketInput.Program.search_ok, ``TicketInput.Program.selected_ok, ``TicketInput.Program.genuine,
      ``TicketLower.actual, ``TicketLower.eventual, ``TicketLower.winner_ok, ``TicketLower.report_ok,
      ``TicketLower.report_winner, ``TicketLower.scan_winner, ``TicketLower.namedScan_valid,
      ``TicketLower.pick_entry, ``TicketLower.odd_sector, ``TicketInput.issue_binomial,
      ``TicketInput.Bin.separated, ``TicketInput.Bin.tap_eq, ``TicketInput.issued,
      ``TicketInput.coeff_relabel, ``TicketInput.coeff_ok, ``TicketInput.Placed.code_ok,
      ``TicketInput.observations_iff, ``TicketInput.RationalView.block_eq,
      ``UniformDigits.Whole.from_bits, ``UniformDigits.Whole.digit_bound,
      ``UniformDigits.Whole.Paid.lift_upper, ``UniformDigits.Whole.Paid.lift_mirror,
      ``UniformDigits.Whole.append_bit, ``UniformDigits.Whole.read_price, ``UniformDigits.Whole.decode_U,
      ``UniformDigits.Whole.bit_of_total, ``UniformDigits.Whole.carry_update,
      ``ExactPrice.RationalOnly.detected,
      ``UniformDigits.BinomialRead.high_list, ``UniformDigits.BinomialRead.Rows.read_price,
      ``UniformDigits.BinomialRead.Rows.full_eq, ``UniformDigits.BinomialRead.digit_mod,
      ``UniformDigits.BinomialRead.Columns.compare, ``UniformDigits.BinomialRead.Columns.truncated,
      ``UniformDigits.BinomialRead.Rows.total_diff, ``TicketAmounts.direct_scale,
      ``TicketAmounts.reference_ok]
    let required := if root == ``selected_rate then common ++
      [``TicketInput.Program.searchAt, ``TicketInput.Program.selectedAt, ``TicketAmounts.base_ok,
        ``TicketAmounts.names, ``TicketAmounts.large, ``TicketAmounts.temperature_gt] else
      if root == ``every_rate then [``TicketInput.Program.all_solutions, ``TicketLower.every_solution] else
      if root == ``original_ok then [``TicketInput.Program.search, ``TicketInput.Program.selected] else
      [``TicketAmounts.A]
    for n in required do
      unless seen.contains n do throwError "expected proof not reached after {root}: {n}"
    logInfo m!"Cumulative proof dependencies through {root}: {seen.size} declarations, {bodies} bodies"
  logInfo m!"No RH or arithmetic endpoint. Axioms: {used.toList}"
