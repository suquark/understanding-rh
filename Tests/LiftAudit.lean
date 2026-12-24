import RH.Bounds.Assembly.DirectCollect
import Lean.Util.FoldConsts
open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis Thermal.Witness
open Certified.RationalRead.LocalBound.FiniteDemand

#print axioms Visit.Sheet.under_residue
#print axioms Visit.Sheet.residue
#print axioms pairedAt

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let excluded := [
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.family,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.exact,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.label,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.originals,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.width,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.rate,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.bounds,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Heat.mapped,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family.integral,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family.collapsed_bound,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family.collapsed,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family.all_edges,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family.move_le,
      `Certified.RationalRead.LocalBound.FiniteDemand.Probe.plain,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.base,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.unit_track,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay.Thin.area]
  let expected := [
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.at_rate,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.heat,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.height,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.drop,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.original,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.compare_at,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.change,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.under_residue,
      `Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.recover]
  for root in [``pairedAt] do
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
    let missing := expected.filter fun n => !seen.contains n
    unless missing.isEmpty do throwError "{root} missing {missing}"
    for n in excluded do
      if seen.contains n then throwError "{root} still uses {n}"
    if seen.contains `RiemannHypothesis then throwError "{root} uses RH"
    logInfo m!"{root} passed {expected.length} positive checks and {excluded.length} exclusions, axioms {axioms.toList}"
