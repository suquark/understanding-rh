import RH.Bounds.PrimePowers.Schedule.WholeEndUpper
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
open Lean RampSingleBand UniformDigits.Whole.End.Single
open Certified.RationalRead.LocalBound.FiniteDemand

#print axioms RampTerminal.per_copy
#print axioms RampTerminal.payment
#print axioms RampTerminal.advance
#print axioms RampTerminal.trim_long
#print axioms Probe.Column.pay
#print axioms RampTerminal.relay
#print axioms RampTerminal.paid_shift
#print axioms RampTerminal.schedule
#print axioms UniformDigits.Whole.End.Single.shared
#print axioms RampSingleBand.install_binomial

-- A single task for one sector implies the bound per copy.
example {P : Type} [Fintype P]
    {M τ a H c C x : ℝ} {y p : P → ℝ} (ha : 0 < a) (hm : 0 < M)
    (mass : τ*c ≤ τ*(a*C)+(∑ j,p j)-M*x)
    (pay : M*H ≤ (∑ j,y j) + τ*c) :
    (H+x)/a ≤ (∑ j, (y j+p j)/a)/M + τ*C/M := by
  rw [←add_div,le_div_iff₀' hm]
  simpa only [add_zero] using RampTerminal.per_copy (δ:=0) (y:=y) (p:=p) (H:=H)
    ha mass (by simpa only [mul_zero,add_zero] using pay)

private def follow (env : Environment) (root : Name) : Elab.Command.CommandElabM (NameSet × NameSet) := do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut project : NameSet := {}
  let mut modules : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let source := env.header.moduleNames[i.toNat]!
    if source.toString.contains "." && !source.toString.startsWith "RH." then continue
    if [`Init,`Lean,`Mathlib,`Std,`Batteries].contains source then continue
    let some info := env.find? n | throwError "missing {n}"
    if info.isPartial || info.isUnsafe then throwError "unsafe dependency {n}"
    project := project.insert n
    modules := modules.insert source
    for d in info.getUsedConstantsAsSet.toList do
      unless seen.contains d do todo := todo.push d
  return (project,modules)

set_option maxHeartbeats 38000000 in
run_cmd do
  let env ← getEnv
  let (seen,modules) ← follow env ``install_binomial
  let (caller,_) ← follow env ``no_initial
  let need := #[`Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.onTask,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.pay,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.mass_bound,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.start_onTask,
    `Certified.RationalRead.LocalBound.FiniteDemand.dummy_bound,
    `Certified.RationalRead.LocalBound.FiniteDemand.localOnTask,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.affine_power,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.box_ratios,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.finite_table,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.sensor_mass,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.table_ratios,
    `RampGeo.Split.Good.before_crossing,
    `RampGeo.Split.Good.row_before,
    `RampGeo.Split.balance_pair,
    `RampGeo.Split.endpoints,
    `RampGeo.Split.local_pair,
    `RampGeo.Split.merge_prices,
    `RampGeo.Split.offer_paired,
    `RampGeo.Split.offer_score,
    `RampGeo.Split.offer_short,
    `RampGeo.Split.original_eq,
    `RampGeo.Split.prepare_both,
    `RampGeo.Split.prepare_group,
    `RampGeo.Split.rate_mix,
    `RampGeo.Split.score_average,
    `RampGeo.launch,
    `RampGeo.paired,
    `RampMass.attach_var,
    `RampMass.restore,
    `RampSingleBand.arithmetic_rows,
    `RampSingleBand.terminal_ratio,
    `RampSingleBand.terminal_reserve,
    `RampSingleBand.terminal_space,
    `RampTags.direct_onTask,
    `RampTags.direct_with_base,
    `RampTags.enter,
    `RampGeo.Split.Plan.paid,
    `RampGeo.Split.Good.single_eq,
    `RampTerminal.paid_shift,
    `RampTerminal.active,
    `RampTerminal.advance,
    `RampTerminal.estimate,
    `RampTerminal.mix,
    `RampTerminal.payment,
    `RampTerminal.per_copy,
    `RampTerminal.read_shift,
    `RampTerminal.relay,
    `RampTerminal.rough_point,
    `RampTerminal.schedule,
    `RampTerminal.trim_long,
    `RampTerminal.trim_short,
    `UniformDigits.BinomialRead.paid,
    `UniformDigits.BinomialRead.ramp,
    `UniformDigits.BinomialRead.split_taps]
  let blocked := #[`RampTerminal.intermediate, `RampTerminal.progress,`RampSingleBand.terminal_price, `RampSingleBand.install_direct,
    `BinaryUpper.first_price,
    `BinaryUpper.fresh_shared,
    `BinaryUpper.price,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.joint,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.joint_rates,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.start,
    `Certified.RationalRead.LocalBound.FiniteDemand.joint_relay,
    `Certified.RationalRead.LocalBound.FiniteDemand.localRate,
    `Certified.RationalRead.LocalBound.FiniteDemand.scoredRate,
    `Certified.RationalRead.LocalBound.FiniteDemand.sum_shared,
    `RampGeo.Split.close_height,
    `RampGeo.Split.direct_step,
    `RampGeo.Split.joint,
    `RampGeo.Split.schedule,
    `RampGeo.firstBlock,
    `RampGeo.schedule,
    `RampGeo.start,
    `RampMass.attach,
    `RampSingleBand.direct_price,
    `RampSingleBand.direct_scaled,
    `RampTags.direct_hot,
    `RampTicket.Step.block,
    `RampTicket.Step.cost,
    `RampTicket.Step.paid,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.combine,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.copies,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.global_weighted,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.local_weighted,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.log_mass,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.mass_combine,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.mass_copies,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.pay_weighted,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.weighted,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.Column.weighted_price,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.joint_pair,
    `Certified.RationalRead.LocalBound.FiniteDemand.Probe.joint_pair_rates,
    `RampTerminal.cancel_point,
    `RampTerminal.close_sensors,
    `RampTerminal.closing,
    `RampTerminal.joined,
    `RampTerminal.joint,
    `RampTerminal.pay_joined,
    `RampTerminal.point_nonneg,
    `RampTerminal.rows_joined,
    `RampTerminal.same_column]
  for n in need do
    unless seen.contains n && caller.contains n do throwError "required proof missing {n}"
  for n in blocked do
    if seen.contains n || caller.contains n then throwError "retired proof reached {n}"
  for n in [``install_binomial,``UniformDigits.Whole.End.Single.shared,
      `UniformDigits.BinomialRead.shared, `UniformDigits.BinomialRead.Rows.install,
      `UniformDigits.Whole.End.Single.recovery, `UniformDigits.BinomialRead.incompatible,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.row_of_empty] do
    unless caller.contains n do throwError "caller missing {n}"
  for (r,n) in [(``RampTerminal.payment,``Probe.Column.pay),
                (``RampTerminal.payment,``Probe.mass_bound),
                (``RampTerminal.payment,``RampTerminal.per_copy),
                (``RampTerminal.relay,``RampTerminal.payment),
                (``RampTerminal.paid_shift,``RampTerminal.relay),
                (``RampTerminal.active,``RampTerminal.paid_shift),
                (``RampTerminal.active,``RampMass.attach_var),
                (``RampTerminal.schedule,``RampTerminal.active),
                (``RampTerminal.schedule,``RampTerminal.advance),
                (``RampTerminal.schedule,``RampTerminal.trim_long),
                (``RampTerminal.advance,``RampGeo.Split.merge_prices),
                (``RampGeo.Split.merge_prices,``RampGeo.Split.endpoints),
                (``install_binomial, ``arithmetic_rows),
                (``arithmetic_rows, ``RampTerminal.schedule),
                (``arithmetic_rows, ``terminal_reserve),
                (``install_binomial, ``UniformDigits.BinomialRead.ramp)] do
    let some proof := env.find? r | throwError "missing {r}"
    let some b := proof.value? (allowOpaque := true) | throwError "missing body {r}"
    unless b.getUsedConstantsAsSet.contains n do throwError "{r} must call {n}"
  for n in [``install_binomial,``no_initial] do
    for ax in ← Lean.collectAxioms n do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
  let gone := #[".single_relay",".sector_pay",".Probe.burn",".column_mass",
    ".FiniteDemand.weight",".Arch.table_bound",".Arch.tap_spare",".Arch.spare",
    ".Tent.rowScale",".Tent.rowScale_pos",".Tent.row_near",".Tent.g_undamped",
    ".FiniteDemand.head_bound",".Split.relative_cancel",".Arch.box_weighted",".Split.average_add",".Split.rate_average"]
  for tail in gone do
    if seen.toList.any (fun n => n.toString.endsWith tail) then
      throwError "Found retired path {tail}"
  logInfo m!"{seen.size} project declarations in {modules.size} modules, {need.size} requirements, {blocked.size} exclusions and {gone.size} retired suffixes."
