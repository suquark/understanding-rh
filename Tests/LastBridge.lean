import Tests.Support.PositionSums
import RH.Digits.Depth.WholeDepthRaw
import RH.Digits.Correction.WholeReadRaw
import RH.Digits.Multiplicity.WeightPaidTag
import RH.Digits.Arithmetic.WeightParamsBox
import RH.Digits.Comparison.WeightViewPaid
import Supplement.Sector.Enumeration
import Lean.Util.FoldConsts
import Lean

open Lean UniformDigits

/-! Check that each actual downstream root still uses its new input.
The axiom scan is unrestricted. The dependency names below are followed
within UniformDigits, which contains all of these arithmetic bridges. -/

#print axioms Whole.RawDepth.tables
#print axioms Whole.read_raw
#print axioms Whole.Tag.lines
#print axioms Weight.Table.corrected
#print axioms Weight.Table.raw
#print axioms Whole.End.listing_ok
#print axioms Whole.E_eq

set_option maxHeartbeats 2500000 in
run_cmd do
  let env ← getEnv
  let retired := [
    `UniformDigits.Weight.Program.parity,
    `UniformDigits.Weight.Program.error_eq,
    `UniformDigits.BinaryDepth.retained,
    `UniformDigits.Weight.Holds.read_error,
    `UniformDigits.OneCompute.Answer.retained,
    `UniformDigits.OneCompute.Answer.constant,
    `UniformDigits.OneCompute.Answer.error,
    `UniformDigits.Weight.Program.last, `UniformDigits.Weight.Program.base,
    `UniformDigits.Weight.Program.mod_two, `UniformDigits.Weight.Program.base_eq,
    `UniformDigits.Weight.Budget.reduced_abs, `UniformDigits.Weight.Budget.first_cap,
    `UniformDigits.Weight.Budget.terminal_ratio, `UniformDigits.Weight.Budget.last_height,
    `UniformDigits.Weight.Budget.base_height, `UniformDigits.Weight.Budget.Tfinal_zero_cap,
    `UniformDigits.Weight.Holds.centred, `UniformDigits.Weight.Holds.read_total,
    `UniformDigits.Weight.Holds.at_W, `UniformDigits.Weight.Holds.above_ordinary,
    `UniformDigits.Weight.Half.N, `UniformDigits.Weight.Half.N_le_previous,
    `UniformDigits.Tape.read_split, `UniformDigits.Tape.Geometry.read_inputs,
    `UniformDigits.Tape.Geometry.split_cover, `UniformDigits.Weight.Half.read,
    `UniformDigits.Weight.Half.cut, `UniformDigits.Weight.Half.cover,
    `UniformDigits.Weight.Program.otherEnd, `UniformDigits.Weight.Budget.other_height,
    `UniformDigits.Weight.Table.held_out, `UniformDigits.Weight.weigh,
    `UniformDigits.Weight.Program.shift, `UniformDigits.Tape.mix,
    `UniformDigits.TapeCompute.rowSource, `UniformDigits.Weight.Program.width,
    `UniformDigits.Weight.Table.Bank, `UniformDigits.Weight.Table.banks,
    `UniformDigits.Weight.Table.Column, `UniformDigits.Weight.Table.RowSlot]
  for n in retired do
    if env.contains n then throwError "retired constant present {n}"
  let probes := [
    (``Weight.Budget.terminal_bound, [``Weight.Budget.delta_bound, ``Weight.Budget.spread_room,
      ``Weight.Program.gain_delta, ``Weight.Program.low_end, ``Weight.finalDelta,
      ``BinomialRow.part, ``BinomialRow.mix]),
    (``Weight.Budget.program_legal, [``Weight.Budget.terminal_bound,
      ``Weight.Budget.source_bound, ``Weight.Budget.S_bound, ``BinomialRow.source]),
    (``Weight.Budget.second_cap, [``Weight.Budget.terminal, ``Weight.Budget.den_nat,
      ``Weight.Budget.late_ratio, ``Weight.Budget.early_ceiling]),
    (``Weight.Budget.T_le, [``Weight.Budget.den_nat, ``Weight.Budget.Tfinal_le,
      ``Weight.Budget.row_le, ``Weight.Program.expo_room]),
    (``Whole.RawDepth.tables, [``Weight.Table.Terms.parity, ``Weight.Table.Terms.z_sub,
      ``Weight.Program.digit, ``Weight.Program.correction,
      ``BinaryDepth.Slice.ofGeometry, ``Weight.Table.strong_down, ``Weight.Table.strong_up, ``Weight.Program.finish]),
    (``Whole.read_raw, [``Weight.Holds.read_residue, ``Weight.Holds.end_sum, ``Weight.Parallel.destination, ``Weight.Holds.residues,
      ``Weight.Program.correction, ``Weight.Program.program_read, ``Weight.Program.finish]),
    (``Whole.Tag.lines, [``Weight.Holds.strip_of_band, ``Weight.Holds.upperG,
      ``Weight.Paid.delta, ``Weight.Program.finish, ``RowGrid.advance,
      ``RowGrid.frame, ``RowGrid.target, ``RowGrid.on_sector]),
    (``Weight.Table.corrected, [``Weight.Budget.z_le, ``Weight.Budget.second_cap,
      ``Weight.Program.finish, ``Weight.Budget.den_nat, ``Weight.Table.Pair.ranges,
      ``Weight.Table.stage_picks]),
    (``Weight.Table.raw, [``Weight.Table.pair, ``Weight.Budget.value_bound, ``Weight.Half.paid,
      ``Weight.Table.outs, ``Weight.Budget.terminal_bound, ``Weight.Budget.program_legal,
      ``Weight.Budget.T_le, ``Weight.Table.pair_total,
      ``Weight.Table.entry_west, ``Weight.Table.store, ``Weight.Table.splitHistory,
      ``Weight.Table.input_next, ``Weight.Table.pick_eq]),
    (``Whole.End.listing_ok, [``Weight.Table.Pair.Finals, ``Weight.Budget.Tfinal,
      ``Weight.Table.History, ``Weight.Table.Choice]),
    (``Whole.E_eq, [``Weight.Table.Terms.E_eq, ``Weight.Table.Terms.o_eq, ``Weight.Table.Terms.o,
      ``Weight.Program.digit, ``Weight.Program.correction, ``Weight.Program.finish])]
  for (root, required) in probes do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if d.isUnsafe || d.isPartial || d.getUsedConstantsAsSet.contains `sorryAx then throwError "non-total declaration {n}"
      for v in d.getUsedConstantsAsSet.toList do
        unless seen.contains v do
          if (`UniformDigits).isPrefixOf v || (`_private).isPrefixOf v then todo := todo.push v
    for v in required do
      unless seen.contains v do throwError "{root} bypassed {v}"
    logInfo m!"{root} verified {required.length} required dependencies"
