import RH.Digits.Assembly.WholeAssembly
import Supplement.Sector.Enumeration
import RH.Bounds.PrimePowers.Schedule.WholeEndUpper
import RH.Digits.Multiplicity.WeightPaidTag
import RH.Digits.Multiplicity.WeightPaidTagInput
import RH.Digits.Correction.WholeReadRaw
import Lean.Util.FoldConsts

/-!
Check body paths separately from the entry points for total price,
place-wise tags and integer reads. Traversal stays in UniformDigits and
private project lemmas. This only checks the local two-fan integration.
-/
open Lean UniformDigits

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for n in [`UniformDigits.BinaryFanPaid.seed_le,
      `UniformDigits.Whole.Paid.lift_initial,
      `UniformDigits.Whole.Paid.liftDiff,
      `UniformDigits.Whole.reading,
      `UniformDigits.Whole.read_end,
      `UniformDigits.Whole.priorView,
      `UniformDigits.Whole.prior_price,
      `UniformDigits.BinaryInitial.Paid.initial,
      `UniformDigits.BinaryInitial.Adjoin,
      `UniformDigits.BinaryInitial.Adjoin.join,
      `UniformDigits.BinaryInitial.extends_iff,
      `UniformDigits.BinaryInitial.closed_upper,
      `UniformDigits.BinaryInitial.integer_upper,
      `UniformDigits.BinaryInitial.fan_upper,
      `UniformDigits.BinaryInitial.fan_reveal, `UniformDigits.BinaryInitial.reveal_family] do
    if env.contains n then throwError "obsolete declaration {n}"
  let roots := [(``Whole.from_bits, [
      ``Whole.digit_bound, ``Whole.step, ``Whole.raw_more_cert, ``Whole.Paid.lift_upper, ``Whole.Paid.lift_mirror,
      ``Whole.Paid.reduce_center, ``Whole.copy_price, ``Whole.Paid.lift_paid, ``Whole.Paid.pair_charge, ``Whole.twoCopies_upper, ``Whole.twoCopies_lower,
      ``Whole.held_upperBit, ``Whole.Endpoint.cert_pull, ``Whole.Endpoint.interpolate, ``Whole.cut,
      ``Whole.append_bit, ``Whole.bit_of_total, ``Whole.stage_right, ``Whole.read_price, ``Whole.decode_U, ``Whole.k_parts,
      ``Whole.Endpoint.at_one, ``Whole.Endpoint.cert_carry, ``BinaryAccount.account, ``BinaryFanPaid.two,
      ``BinaryFanPaid.pads, ``BinaryChoice.mask_cost, ``BinaryInitial.bit_lower,
      ``BinaryInitial.chain_lower, ``BinaryInitial.direct_fan, ``BinaryInitial.leafSum,
      ``BinaryInitial.path, ``BinaryChoice.points, ``BinaryChoice.direction_ne,
      ``BinaryChoice.input_subset, ``BinaryChoice.carried, ``BinaryChoice.stopped,
      ``BinaryView.retain, ``BinarySquare.Grid.retain, ``BinarySquare.Sources.inverse_low,
      ``BinarySquare.Sources.recover_v, ``BinarySquare.Sources.recover_y,
      ``BinarySquare.Scheme.difference, ``BinarySquare.Sources.left_above,
      ``BinarySquare.Profile.output_strict, ``BinaryCompute.upperWord, ``BinaryCompute.second]),
    (``Whole.End.Single.charge, [``BinaryFanPaid.budget]),
    (``BinomialRead.Rows.full_eq, [``BinaryCompute.Seed.mask_sum, ``BinaryCompute.Seed.signal,
      ``Whole.table_le_full, ``BinomialRead.Rows.targets]),
    (``Whole.End.listing_ok, [``Whole.End.encode, ``Whole.End.order, ``Whole.End.listing]),
    (``Whole.End.Single.no_initial, [``Whole.End.x_left, ``Whole.End.Single.recovery,
      ``Whole.End.Single.charge, ``Whole.End.Single.lines, ``Whole.End.Single.shared]),
    (``Whole.End.x_left, [``BinaryView.signal_left, ``BinaryView.bit_left, ``BinaryCompute.Seed.signal]),
    (``Whole.Tag.lines, [``BinaryCompute.Seed.start, ``BinaryCompute.Seed.operand]),
    (``Whole.read_raw, [``BinaryCompute.Seed.mask_sum, ``BinaryCompute.Seed.firstRank,
      ``BinaryCompute.xRank, ``BinaryCompute.yRank,
      ``BinaryView.origin_le, ``Weight.Table.geo]),
    (``Whole.Tag.individual, [``BinaryCompute.Seed.component, ``BinaryCompute.Seed.firstBit,
      ``BinaryCompute.xRank, ``BinaryCompute.yRank]),
    (``BinaryCompute.Seed.signal, [``BinaryCompute.Seed.component, ``BinaryCompute.Seed.operand,
       ``BinaryCompute.upperWord])]
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut queue := #[root]
    while let some name := queue.back? do
      queue := queue.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some c := env.find? name | throwError "missing declaration {name}"
      for d in c.type.getUsedConstantsAsSet do
        if (env.find? d).isNone then
          let mod := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i.toNat]!
          logError m!"{mod} contains {name} with missing type dependency {d}"
      let some body := c.value? (allowOpaque := true) | continue
      for d in body.getUsedConstantsAsSet do
        if (env.find? d).isNone then
          let mod := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i.toNat]!
          logError m!"{mod} contains {name} referring to missing {d}"
        if d == `sorryAx then throwError "incomplete proof in {name}"
        if (`UniformDigits).isPrefixOf d || (`_private).isPrefixOf d then
          if !seen.contains d then queue := queue.push d
    if root == ``Whole.End.Single.no_initial && seen.contains ``Whole.End.encode then
      throwError "assignment encoding is not needed for the local upper bound"
    for name in required do
      if !seen.contains name then logError m!"{root} has no checked body path to {name}"
    logInfo m!"Checked {required.length} declaration paths from {root}"
#print axioms UniformDigits.Whole.digit_bound
#print axioms UniformDigits.Whole.from_bits
#print axioms UniformDigits.Whole.Tag.lines
#print axioms UniformDigits.Whole.read_raw
#print axioms UniformDigits.Whole.Tag.individual
#print axioms UniformDigits.Whole.End.Single.no_initial
#print axioms UniformDigits.BinomialRead.Rows.full_eq
