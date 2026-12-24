import RH.Digits.Assembly.WholeAssembly
import RH.Digits.Multiplicity.WeightPaidTag
import Lean.Util.FoldConsts

namespace UniformDigits.RowGrid
variable {D : OneBox.Layout} (a : D.layout.Fan)

theorem uniform :
    angle D D.r = (a.b-a.a)/(BinaryChoice.hi a-a.a) ∧
      gap D = (angle D D.r - angle D 0)/D.r := by
  have hr : (0:ℝ) < D.r := Nat.cast_pos.mpr (D.digits.trans_le D.length)
  constructor
  · rw [exact_end,BinaryChoice.hi,Boxes.Layout.Fan.slope,add_sub_cancel_left,
      mul_comm,div_mul_eq_div_div,div_self (sub_pos.mpr a.bounds.gap).ne',one_div]
  · rw [exact_end,start,gap,extra]
    let q := D.q
    change (1 - 2*D.box.ρ)/((D.r:ℝ)*(q-1)) +
      (D.upperFrac⁻¹ - (1 + (D.box.ρ + (D.r:ℝ)/D.r*(1 - 2*D.box.ρ))/(q-1))) / D.r =
      (D.upperFrac⁻¹ - (1 + (D.box.ρ + ((0:ℕ):ℝ)/D.r*(1 - 2*D.box.ρ))/(q-1))) / D.r
    rw [div_self hr.ne',Nat.cast_zero,←div_div]
    ring

theorem endpoints (hq : D.q = 2) :
    D.upperFrac = 1/2 + 2 * D.layout.χ ∧ D.lowerFrac = 1/2 - 2 * D.layout.χ ∧
    Weight.Parallel.coef D D.lowerFrac = D.lowerFrac / D.upperFrac ∧
    Weight.Parallel.coef D D.upperFrac = 1 := by
  refine ⟨?_,?_,?_,Weight.Parallel.top D⟩
  · rw [OneBox.Layout.upperFrac,hq]; ring
  · rw [OneBox.Layout.lowerFrac,hq]; ring
  rw [Weight.Parallel.coef,exact_end,mul_comm,div_eq_mul_inv]

end UniformDigits.RowGrid

/-! The two estimates on the same assignment set. Dependencies here
are restricted to the UniformDigits namespace. -/
open Lean
open UniformDigits

#print axioms Whole.Paid.lift_upper
#print axioms Whole.Paid.lift_mirror
#print axioms Whole.append_bit
#print axioms Whole.decode_U
#print axioms Whole.Tag.y_tag
#print axioms Whole.digit_bound
#print axioms Whole.read_raw
#print axioms Whole.step
#print axioms Whole.read_price
#print axioms Whole.from_bits
#print axioms Whole.Tag.individual
#print axioms Whole.Tag.pair_of_band
#print axioms Whole.Tag.lines
#print axioms Weight.Table.entry_west
#print axioms Weight.Holds.read_residue
#print axioms Weight.Parallel.holds
#print axioms Weight.Parallel.destination
#print axioms RowGrid.uniform
#print axioms RowGrid.endpoints

private def localBody (env : Environment) (root : Name) : NameSet := Id.run do
  let mut queue := #[root]
  let mut seen : NameSet := {}
  let mut j := 0
  while j < queue.size do
    let a := queue[j]!
    j := j+1
    if seen.contains a then continue
    seen := seen.insert a
    let some c := env.find? a | continue
    let some e := c.value? (allowOpaque := true) | continue
    for d in e.getUsedConstantsAsSet.toList do
      if (`UniformDigits).isPrefixOf d || d.toString.contains ".UniformDigits." then
        queue := queue.push d
  return seen

run_cmd do
  let env ← getEnv
  let check := fun (root : Name) (yes no : List Name) => do
    let deps := localBody env root
    for d in yes do
      unless deps.contains d do throwError "missing {d} in {root}"
    for d in no do
      if deps.contains d then throwError "unexpected {d} in {root}"
    logInfo m!"{root} passed {yes.length} inclusions and {no.length} exclusions"
  let old := [`UniformDigits.Whole.actual_bit,
    `UniformDigits.Whole.before_update,
    `UniformDigits.Whole.complete,
    `UniformDigits.Whole.complete_paper,
    `UniformDigits.Whole.decoded,
    `UniformDigits.Whole.offset_free,
    `UniformDigits.Whole.price_known,
    `UniformDigits.Whole.radix,
    `UniformDigits.Whole.stage_left,
    `UniformDigits.Whole.writeBit,
    `UniformDigits.Whole.write_update,
    `UniformDigits.Whole.read_low,
    `UniformDigits.Whole.lowSum,
    `UniformDigits.Whole.written_bits,
    `UniformDigits.Whole.written_value,
    `UniformDigits.Whole.write_cast,
    `UniformDigits.Whole.split_at_axis,
    `UniformDigits.Whole.offset,
    `UniformDigits.Whole.known,
    `UniformDigits.Whole.at_end,
    `UniformDigits.Whole.at_start,
    `UniformDigits.Whole.before_succ,
    `UniformDigits.BinaryFanPaid.seed_le,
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
    `UniformDigits.Whole.C,`UniformDigits.Whole.transfer,`UniformDigits.Whole.pair_transfer,
    `UniformDigits.Whole.combine,`UniformDigits.Whole.reduceLabels,`UniformDigits.Whole.written_sum,
    `UniformDigits.Whole.Endpoint.shares_free,`UniformDigits.Whole.Endpoint.cert_read,
    `UniformDigits.Whole.Endpoint.wall_read,`UniformDigits.Paired.kept_coords,`UniformDigits.RowGrid.endpoint,
    `UniformDigits.RowGrid.ratio,`UniformDigits.RowGrid.diff,`UniformDigits.BinaryInitial.fan_reveal,`UniformDigits.BinaryInitial.reveal_family,
    `UniformDigits.Tape.read_split,`UniformDigits.Tape.Geometry.read_inputs,
    `UniformDigits.Tape.Geometry.split_cover,`UniformDigits.Weight.Half.N,
    `UniformDigits.Weight.Half.N_le_previous,`UniformDigits.Weight.Holds.at_W,
    `UniformDigits.Weight.Holds.above_ordinary,`UniformDigits.Weight.Half.read,`UniformDigits.Weight.Program.otherEnd]
  for d in old do
    if env.contains d then throwError "old declaration {d} is still loaded"
  let fan := [``BinaryFanPaid.two,``BinaryFanPaid.pads,``BinaryInitial.Paid.fan,
    ``BinaryInitial.chain_lower,``BinaryInitial.direct_fan,``BinaryChoice.mask_cost,
    ``Weight.Table.one,``Weight.Table.entry_west,``Weight.Table.base_out,``Weight.Half.paid]
  let sites := [``BinaryChoice.stopped,``BinaryChoice.carried,``BinaryChoice.input_subset]
  let read := [``Whole.read_raw,``Weight.Holds.read_residue,``Weight.Holds.pieces,
    ``Tape.Geometry.earlier_cover,``Weight.Parallel.holds,
    ``Weight.Parallel.destination,``Weight.Holds.end_sum,``RowGrid.step,``RowGrid.exact_end]
  let tags := [``Whole.Tag.pair_of_band,``Weight.Holds.strip_of_band,``Weight.Paid.delta,``Weight.Fan.Table.on_target,
    ``RowGrid.frame,``RowGrid.advance,``RowGrid.target,``RowGrid.on_sector]
  let lifted := [``Whole.Paid.lift_upper,``Whole.Paid.reduce_center,``Whole.copy_price,
    ``Whole.Paid.lift_mirror,``Whole.Paid.pair_charge,
    ``BinaryInitial.Paid.pair,``Whole.twoCopies_upper,``Whole.twoCopies_lower]
  let added := [``Whole.cut,``Whole.carry_update,``Whole.held_upperBit,
    ``Whole.Endpoint.cert_carry,``Whole.append_bit]
  let decoded := [``Whole.cut,``Whole.read_all,``Whole.adjustment_free,``Whole.stage_right,
    ``Whole.total_mod,``Whole.low_zero,``Whole.corrected_term,``Whole.actual_word,
    ``Whole.digit_cut,``Whole.bit_of_total,``Whole.divide_mod,``Whole.parts_eq,
    ``Whole.decode_U,``Whole.rebuild_y,``Whole.middle_held,``Whole.dividend_mod]
  let retired := [`UniformDigits.Whole.Paid.initial,`UniformDigits.Whole.Paid.mirror] ++ old
  check ``Whole.Paid.lift_upper [``Whole.Paid.reduce_center,``Whole.copy_price] [``Whole.Paid.lift_paid,``BinaryInitial.Paid.fan,``BinaryInitial.Paid.pair]
  -- No free correction and no final read are assumed when pricing a new bit.
  check ``Whole.step (lifted ++ added ++ fan ++ sites)
    ([``Whole.read_price,``Whole.adjustment_free,``Whole.stage_right] ++ retired)
  let observed := [``BinaryChoice.stopped,``BinaryChoice.carried,
    ``BinaryChoice.direction_ne,``BinaryChoice.inherited,``BinaryChoice.fork,``Straight.along_order]
  check ``Whole.append_bit [``Whole.cut,``Whole.carry_update]
    ([``Whole.stage_right,``Whole.read_raw,``Whole.adjustment_free,``Whole.read_all] ++ fan)
  check ``Whole.adjustment_free ([``Whole.stage_E,``Whole.stage_right] ++ read ++ observed)
    (``BinaryChoice.input_subset :: fan)
  check ``Whole.read_price (decoded ++ read ++ observed) ([``BinaryChoice.input_subset,``Whole.append_bit] ++ fan)
  check ``Whole.decode_U [``Whole.y_eq,``Whole.dividend_mod,``Whole.parts_cast] (fan ++ read)
  check ``Whole.from_bits ([``Whole.digit_bound,``Whole.step,``Whole.read_price,``Weight.Table.store,
    ``Whole.table_H,``Whole.k_parts,``Whole.quotientLow_range,``Whole.carryCode_range,
    ``Whole.upper_reserve_paper] ++ lifted ++ added ++ decoded ++ fan ++ sites ++ read) retired
  check ``Whole.Tag.individual [``BinaryChoice.inherited,``BinaryChoice.cover,``BinaryChoice.fork] (``Whole.step :: retired)
  check ``Whole.Tag.lines ([``Weight.Table.store,``Whole.Tag.y_tag,``Whole.y_eq,
    ``Whole.hold_U,``Whole.hold_V,``Whole.hold_k] ++ tags) (``Whole.step :: retired)
