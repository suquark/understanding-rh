import RH.Coefficients.FiniteCuts.Products.StripRead
import RH.Bounds.PrimePowers.Transfer.TermHot
import Lean.Util.FoldConsts

open Lean

set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  for n in [`RH.Coefficients.Score.CycleSystem, `RH.Coefficients.Score.RotDivides,
                 `RH.Coefficients.FiniteCuts.Products.Apply,
                 `RH.Coefficients.FiniteCuts.Products.Cover,
                 `RH.Coefficients.FiniteCuts.Products.Product] do
    if env.header.moduleNames.contains n then throwError "unexpected import {n}"
  for n in [
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer.WallMask.resolve,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.from_resolution,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.install,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.together,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.family_shadow_run,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.appendMany,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.More.seeds,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.start_masks] do
    if env.contains n then throwError "retired entry {n}"
  let mut seen : NameSet := {}
  let mut stack := #[`RampTags.direct_background,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.Test.product,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.Test.coarse,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.Test.slice,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.Test.output]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "missing declaration {n}"
    for dep in d.getUsedConstantsAsSet.toList do
      if (dep.getRoot == Name.mkSimple "OAI" || dep.getRoot == Name.mkSimple "_private" ||
          dep.getRoot == Name.mkSimple "PowerProjection") && !seen.contains dep then
        stack := stack.push dep
  for n in [`OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Embeds.tag,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.Bound.joint,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.Works.pair,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.append_more,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.combine_bound,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.price,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.start_reference,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.substitute,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.terminal,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.consume,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Board.works,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Book.read,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Ready.free,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Receipt.collectAll,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Soft.strong,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.sup,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.replace_one,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.shadow_on,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.price_seeds,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.middle,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.prepare,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.finite_free,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.finite_lower,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.joint,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.mul_profile,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.step,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.plain,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.scale,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer.Cut.priced,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.bisect,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Tables.supply,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box.grid_paid,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box.grid_price,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box.supply_eq,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box.supply_tilt_eq,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box.system_price,
                 `PowerProjection.read_dvd,
                 `PowerProjection.read_shift,
                 `PowerProjection.read_payable,
                 `PowerProjection.shifted_payable,
                 `PowerProjection.power_eq,
                 `PowerProjection.row_eq,
                 `PowerProjection.power_both,
                 `PowerProjection.row_both,
                 `PowerProjection.undo,
                 `PowerProjection.J_zero] do
    unless seen.contains n do throwError "missing dependency {n}"
  for n in [`OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.mul_add,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Can.product,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.center,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.level,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct.room,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Piece.high,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Piece.product_outside,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.RegionFormula,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Request,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Request.apply,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Split.product,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Split.miss,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.cuts,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.realize,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.respects,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.move,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.wireCharge] do
    if seen.contains n then throwError "unexpected dependency {n}"
  for n in [`OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Comparison.Rated.conv_shift,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Comparison.Rated.mul,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Comparison.Rated.product_order,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Comparison.compile,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper.Comparison.cross_u,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Receipt.transport,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Tag.mul_side,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.exact_pair,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.pair,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.rules,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.sideMask,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.PanelPair.wire,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Scalar.rate_scaled,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.fraction,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.dwork,
                 `RampTags.Book.read,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Cycles.unit_eq,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Cycles.unit_floor,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Lift.scalar,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Lift.bound,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Lift.frob,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Lift.integral,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.clip,
                 `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.assemble,
                 `RampTags.prepare] do
    if seen.contains n then throwError "retired dependency {n}"
  logInfo m!"Test.product and direct_background checked {seen.size} dependencies"
