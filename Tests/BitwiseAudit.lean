import RH.Digits.Assembly.WholeRead
import RH.Digits.Arithmetic.WeightBound
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean

/-! This audit follows proof bodies only within the local UniformDigits
namespace. It is independent of the source files and uses no evaluation
of the integer program. -/
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `WeightTransportPascal then
    throwError "the old weighted Pascal module is still imported"
  for n in [`UniformDigits.Line.Formula.piece, `UniformDigits.Line.Parts.change, `UniformDigits.Line.contact, `UniformDigits.Line.cross_list, `UniformDigits.Line.sweep, `UniformDigits.Line.unchanged,
      `UniformDigits.PositiveRead.paired, `UniformDigits.PositiveRead.two_sides, `UniformDigits.PositiveRead.bits,
      `UniformDigits.PositiveRead.carry, `UniformDigits.Weight.Program.end_read, `UniformDigits.Weight.Program.modulus, `UniformDigits.Weight.Program.wgt, `UniformDigits.Weight.pascal,
      `UniformDigits.Weight.pascal_row, `UniformDigits.Weight.first_divisor,
      `UniformDigits.Weight.Read.sides, `UniformDigits.Tape.read_split,
      `UniformDigits.Weight.Half.N_le_previous, `UniformDigits.Weight.Holds.at_W,
      `UniformDigits.Weight.Half.read, `UniformDigits.Weight.Half.cover,
      `UniformDigits.Weight.Program.otherEnd, `UniformDigits.Weight.Program.half] do
    if env.contains n then throwError "obsolete declaration {n}"
  for retired in [`RH.Digits.Labels.ResidueSplit, `RH.Digits.Marginal.PairedThird,
      `RH.Digits.Labels.Certificates, `RH.Digits.Assembly.WholeTransfer, `RH.Digits.Assembly.WholeTransferTable,
      `RH.Digits.Assembly.WholeTransferLabels, `RH.Digits.Increments.WholeClip,
      `RH.Digits.Increments.WholeClipSites] do
    if env.header.moduleNames.contains retired then throwError "retired dependency {retired}"
  let mut seen : NameSet := {}
  let mut roots := #[`UniformDigits.Whole.read_price]
  let mut i := 0
  while i < roots.size do
    let n := roots[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "cannot find {n}"
    let mut kids := c.type.getUsedConstantsAsSet
    if let some body := c.value? (allowOpaque := true) then
      kids := kids.union body.getUsedConstantsAsSet
    for k in kids do
      if k == `sorryAx then throwError "hole in {n}"
      if k.toString.contains "UniformDigits." then roots := roots.push k
  for n in [`UniformDigits.Whole.read_price, `UniformDigits.Whole.read_all,
      `UniformDigits.Whole.total_mod, `UniformDigits.Whole.parts_low,
      `UniformDigits.Whole.stage_E, `UniformDigits.Whole.stage_right,
      `UniformDigits.Whole.actual_word, `UniformDigits.Whole.rebuild_y,
      `UniformDigits.Whole.bit_of_total, `UniformDigits.Whole.digit_cut,
      `UniformDigits.Whole.low_zero, `UniformDigits.Whole.adjustment_free,
      `UniformDigits.Whole.corrected_term, `UniformDigits.Whole.divide_mod,
      `UniformDigits.Whole.decode_U, `UniformDigits.Whole.dividend_mod,
      `UniformDigits.Whole.middle_held, `UniformDigits.Weight.Program.program_read, `UniformDigits.Weight.Program.gain_delta, `UniformDigits.Weight.Program.weighted_row,
      `UniformDigits.Weight.Program.coefficient, `UniformDigits.Weight.Program.rowScale, `UniformDigits.Weight.Holds.residues,
      `UniformDigits.Weight.Holds.read_residue, `UniformDigits.Weight.Read.preceding,
      `UniformDigits.Weight.Read.row, `UniformDigits.Weight.Holds.end_sum,
      `UniformDigits.Weight.Holds.final_right, `UniformDigits.Weight.Holds.upperG,
      `UniformDigits.PositiveRead.Rules.residue, `UniformDigits.BinaryRead.Available.both_sides,
      `UniformDigits.Straight.at_left, `UniformDigits.Straight.at_middle, `UniformDigits.Straight.segment_sum,
      `UniformDigits.Straight.along_order, `UniformDigits.Straight.left_term,
      `UniformDigits.Line.meet, `UniformDigits.Line.partial_sum, `UniformDigits.Line.deduct,
      `UniformDigits.Weight.Holds.pieces, `UniformDigits.Weight.Read.earlier_mod,
      `UniformDigits.Tape.Geometry.earlier_cover, `UniformDigits.Weight.Parallel.holds,
      `UniformDigits.Weight.Parallel.destination,
      `UniformDigits.RowGrid.step, `UniformDigits.RowGrid.exact_end,
      `UniformDigits.BinaryRead.Available.split_pair, `UniformDigits.BinaryRead.Available.by_order] do
    unless seen.contains n do throwError "missing dependency {n}"
    logInfo m!"reachable {n}"

#print axioms UniformDigits.Whole.read_price
#print axioms UniformDigits.Weight.Budget.terminal_bound
#print axioms UniformDigits.Weight.Program.program_read
