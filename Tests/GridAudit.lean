import RH.Prices.Station.PaidSeed
import RH.Prices.Fractions.ScaleMotion
import RH.Prices.Height.Inputs
import Lean.Util.FoldConsts
open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open Certified.Kit.LocalSheet.Dynamic
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open InsertRows
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem stock_after_squares (K : Type) [Field K] [CharZero K]
    : (ShortFit.allowedKit K).Seed :=
  Certified.Kit.seed_one inputD_pos inputFailures

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let forbid := [`RH.Coefficients.Sectors.HeatLayers,
    `RH.Tensor.Crossing,`RH.Tensor.Edges.Crossing,
    `RH.Prices.Planar.Routes, `RH.Prices.Planar.ProjectedCut, `RH.Prices.Planar.Dimensions,
    `RH.Prices.Planar.Rounding, `RH.Prices.Planar.FiniteCross, `RH.Prices.Planar.FiniteChart,
    `RH.Prices.Planar.SquareStep, `RH.Prices.Planar.FiniteMotion, `RH.Prices.Planar.FinitePara,
    `RH.Prices.Planar.FiniteMidpoint, `RH.Prices.Planar.FiniteTriangle,
    `RH.Prices.Motion, `RH.Prices.Fractions.Stairs, `RH.Prices.Fractions.RowStep]
  let must := [``Quotation.upper,``Pose.Prepared.joint,``Quotation.prepare,``Quotation.paired,
    ``both_cuts,``anticommutator,``ofSheet,``edge_close]
  let first := [``InsertRows.Rows.joint, ``InsertRows.Sharp.parallelMarks,
    ``InsertRows.Diagram.regular,``InsertRows.Diagram.wide_scales,``FiniteRoutes.MetricGrid.seed,
    ``FiniteRoutes.MetricGrid.place_grid,``InsertRows.Uniform.Regular.seed,``inputFailures,
    ``InsertRows.Uniform.GridEstimate, ``InsertRows.Uniform.on_grid,
    ``InsertRows.Uniform.Regular.family, ``InsertRows.Uniform.Regular.convexWithin,
    ``InsertRows.Uniform.Regular.grid_gram, ``InsertRows.Uniform.Regular.heat_gram,
    ``InsertRows.Uniform.Regular.bounded, ``HeatGrid.double_count,``HeatGrid.square_mesh,
    ``HeatGrid.square_upper,``InsertRows.Uniform.Lattice.Weighted,``InsertRows.Uniform.Lattice.variance,
    ``InsertRows.Uniform.Lattice.integers,
    ``BoseInsertion.Cook.cost_extrude_by, ``BoseInsertion.Cook.compare_subsets,
    ``BoseInsertion.Cook.selection_cost, ``PriceDescent.Window.Family.subset_law,
    ``Graded.Word.wire_menu]
  let next := [``InsertRows.Uniform.Regular.bounded,``InsertRows.Uniform.Regular.between]
  let roots := [(``stock_after_squares,first),(``InsertRows.Uniform.Regular.convexWithin,next)]
  for (root,extra) in roots do
    let mut pending := #[root]
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      if [`RiemannHypothesis, `sorryAx, `FiniteRoutes.Chart.gram_bound,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.compare_hinges_by,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.stock,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid.midpoint_le,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid.parallelogram,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid.square_abs,
          `InsertRows.Uniform.Lattice.reflect,
          `InsertRows.Uniform.Lattice.lower,
          `InsertRows.Uniform.Lattice.on_side,
          `InsertRows.Uniform.Lattice.compare,
          `InsertRows.Uniform.Lattice.inside,
          `InsertRows.Uniform.Lattice.side,
          `InsertRows.Uniform.Lattice.Small,
          `OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid.Turn,
          `InsertRows.Uniform.Lattice.small_zero,
          `InsertRows.Uniform.Lattice.along,
          `InsertRows.Uniform.Lattice.across,
          `InsertRows.Uniform.Lattice.down,
          `Certified.Derivation.initial].contains n then throwError "{root} reaches {n}"
      if let some i := env.getModuleIdxFor? n then
        let owner := env.header.moduleNames[i.toNat]!
        for banned in forbid do
          if banned.isPrefixOf owner then throwError "{root} reaches {n} via {owner}"
      let some c := env.find? n | throwError "missing {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial {n}"
      let mut deps := c.type.getUsedConstantsAsSet
      match c with
      | .axiomInfo _ =>
        unless [`propext,`Classical.choice,`Quot.sound].contains n do
          throwError "unapproved axiom {n}"
        axs := axs.insert n
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let some b := c.value? (allowOpaque := true) | throwError "missing body {n}"
        deps := deps.union b.getUsedConstantsAsSet
      | _ => _root_.Pure.pure ()
      for m in deps.toList do
        unless seen.contains m do pending := pending.push m
    for n in must ++ extra do
      unless seen.contains n do throwError "{root} misses {n}"
    logInfo m!"{root} reaches {seen.size} declarations including {must.length+extra.length} required, excludes crossing and relay, axioms {axs.toList}"

#print axioms stock_after_squares
#print axioms InsertRows.Diagram.regular
#print axioms InsertRows.Uniform.Regular.convexWithin

#print axioms InsertRows.seed_one
#print axioms Certified.Kit.seed_one
