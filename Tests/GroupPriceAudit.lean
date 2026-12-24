import RH.Digits.Comparison.BinaryFanPaid
import RH.Digits.Increments.WholeEndpointGain
import RH.Digits.Assembly.WholeAssembly
import Lean.Util.FoldConsts

/-! These checks inspect proof bodies as well as theorem statements.
The two fan prices, the integer comparison and the two physical share
bounds use the same injection lower bound. The endpoint instead interpolates
one corrected bit, with an explicit charge for the earlier carry. -/
open Lean UniformDigits
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let pre := `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
  let labels := `OAI.NumberTheory.ExtendedRiemannHypothesis
  for retired in [`View.read, `Shares, `View.Shared.group, `Read.total, `Read.value, `Profile.mask_plus_omit,
      `Profile.mask_sumElim, `Profile.span_sums, `Shares.part_unit] do
    if env.contains (labels ++ retired) then throwError "obsolete import {retired}"
  for retired in [`baseline_bool, `maskCost, `maskCost_nonneg,
      `weighted_baseline, `graded_baseline, `freshCost, `maskCost_swap, `liveCenter, `readFee, `contract_read,
      `contract_weighted, `freshCost_eq_value, `read_ceiling, `freshCost_mid_ge, `freshCost_equiv,
      `baseline_mid_le, `maskCost_group, `freshCost_bool, `freshCost_eq,
      `baseline_single, `center_read_fresh, `value_scale] do
    if env.contains (pre ++ retired) then throwError "obsolete import {retired}"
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
      `UniformDigits.Whole.transfer, `UniformDigits.Whole.pair_transfer,
      `UniformDigits.Whole.Endpoint.shares_free, `UniformDigits.Whole.Endpoint.cert_read,
      `UniformDigits.Whole.Endpoint.wall_read, `UniformDigits.BinaryInitial.fan_reveal, `UniformDigits.BinaryInitial.reveal_family] do
    if env.contains n then throwError "obsolete declaration {n}"
  let fan := [``BinaryInitial.Paid.fan, ``BinaryInitial.chain_lower, ``BinaryInitial.path,
      ``BinaryChoice.points, ``BinaryChoice.carry, ``BinaryChoice.stop, ``BinaryChoice.direction_ne,
      ``BinaryInitial.bit_lower, ``BinaryChoice.mask_cost,
      ``BinaryInitial.direct_fan, ``BinaryInitial.leafSum, ``BinaryInitial.fanView]
  let lifted := [``Whole.Paid.lift_paid, ``Whole.Paid.pair_charge, ``Whole.Paid.raw_budget,
      ``BinaryInitial.Paid.pair, ``Whole.twoCopies_upper, ``Whole.twoCopies_lower,
      ``Whole.splitHeight, ``Whole.zLabel, ``BinaryInitial.direct_bit] ++ fan
  let baseline := [``ShareTransfer.injection_lower, ``ShareTransfer.pair_sep, ``ShareTransfer.known, ``ShareTransfer.carry, ``ShareTransfer.convex]
  let endpoint := [``Whole.endpoint, ``Whole.Endpoint.cert_carry,
      ``Whole.Endpoint.compare_scaled, ``Whole.Endpoint.interpolate,
      ``Probes.Rows.forgetIndex, ``Probes.Rows.costs_mix, ``Probes.Rows.mix_views, ``Probes.Rows.scale_views,
      ``Probes.Rows.completion, ``Ice.center_prod, ``Ice.center_copies_width]
  for (root,path) in [
      (``BinaryFanPaid.two,``BinaryFanPaid.one_fan :: fan),
      (``BinaryFanPaid.pads,fan),
      (``BinaryInitial.integer_lower,[``BinaryInitial.bit_lower]),
      (``Whole.Paid.lift_upper,[``Whole.Paid.reduce_center,``Whole.copy_price,
        ``OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.Paired.under,
        ``Ice.center_comap_le,``Ice.center_copies_width]),
      (``Whole.Paid.lift_mirror,``BinaryInitial.Paid.mirror :: lifted),
      (``Whole.step,[``Whole.Endpoint.cert_pull,``Whole.Endpoint.at_one]),
      (``Whole.Endpoint.at_one,endpoint)] do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if d.isUnsafe || d.isPartial then throwError "non-total declaration {n}"
      match d with
      | .axiomInfo _ =>
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "unexpected axiom {n}"
        axioms := axioms.insert n
      | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
        if (d.value? (allowOpaque := true)).isNone then throwError "missing body {n}"
      | _ => Pure.pure ()
      for m in d.getUsedConstantsAsSet.toList do
        unless seen.contains m do todo := todo.push m
    if root == ``Whole.Endpoint.at_one && seen.contains ``Whole.Endpoint.cert_pull then
      throwError "the mask interpolation still moves the extra label"
    if root == ``Whole.Paid.lift_upper then
      for name in [``Whole.Paid.lift_paid,``Whole.Paid.pair_charge,``BinaryInitial.Paid.fan,``BinaryInitial.Paid.pair,``BinaryInitial.Paid.advance] do
        if seen.contains name then throwError "the pad upper bound still rebuilds {name}"
    if root == ``Whole.Endpoint.at_one || root == ``Whole.Paid.lift_upper then
      for name in baseline do
        if seen.contains name then throwError "single-bit comparison still uses {name}"
    for name in path ++ (if root == ``Whole.Endpoint.at_one || root == ``Whole.Paid.lift_upper then [] else baseline) do
      unless seen.contains name do throwError "{root} bypassed {name}"
    if seen.contains (pre ++ `freshCost) then throwError "{root} still expands fresh reads"
    if seen.contains `RiemannHypothesis then throwError "{root} uses RH"
    logInfo m!"{root} checks passed, {seen.toList.length} constants, axioms {axioms.toList}"
