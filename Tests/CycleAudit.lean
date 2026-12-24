import RH.Bounds.PrimePowers.Sector.SectorActual
import RH.Tensor.Regroup.Failure
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Recheck the same denominator, the actual driver and the calls to
the one iteration on both sides of the change of grouping. -/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Lean Params Switch
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open scoped Classical
namespace EntryAudit

#print axioms inputFailures
#print axioms Certified.Derivation.initial
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.stock

example : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Failures
    (branchDenom (4*Separator.cutCap (12*2^(cutSize+1)))) (needed cutSize) :=
  failures

example (n : ℕ) (hn : 0 < n) : ¬ TensorBlocks.Side.Passes (4*baseD) (TensorBlocks.Side.rate baseD baseR+TensorBlocks.Side.rate baseD baseR+8) n :=
  inputNoLength n hn

example : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Failures (4*baseD) (TensorBlocks.Side.rate baseD baseR) :=
  inputFailures

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut modules : NameSet := {}
  let mut todo := #[``OAI.NumberTheory.ExtendedRiemannHypothesis.stock]
  let mut localCount : Nat := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some i := env.getModuleIdxFor? n | continue
    let source := env.header.moduleNames[i.toNat]!
    unless source.toString.startsWith "RH." do continue
    let some info := env.find? n | throwError "missing {n}"
    if info.isPartial || info.isUnsafe then throwError "unsafe dependency {n}"
    if n.toString.contains ".PublicLight." || n.toString.contains ".CountGrant." then
      throwError "detour through retired support checks {n}"
    if source.toString.startsWith "RH.Tensor.Regroup." || source.toString.startsWith "RH.Tensor.Simulation.Ring"
        || source.toString == "RH.Tensor.Planar.CycleCable" then
      localCount := localCount+1
      modules := modules.insert source
    for d in info.getUsedConstantsAsSet.toList do
      unless visited.contains d do todo := todo.push d
  let required := [
    ``Certified.Derivation.initial,
    ``inputFailures,
    ``failures,
    ``impossible_at_switch,
    ``Switch.regroup,
    ``Switch.decode,
    ``Switch.Source.of_run,
    ``Switch.Source.encode,
    ``Switch.Source.rigid,
    ``Switch.Opening.displays_unique,
    ``Switch.Selected.test,
    ``Switch.short_link,
    ``Separator.RankSep.Record.exactly_once,
    ``Separator.RankSep.test,
    ``tight_width,
    ``initial,
    ``run,
    ``back,
    ``round,
    ``Switch.code,
    ``Switch.joinOfRegroup,
    ``Switch.PublicCompiler.finish,
    ``Switch.compilePublic,
    ``PublicRows.fast,
    ``PublicRows.valid,
    ``PublicRows.complete,
    ``PublicRows.ticket_iff,
    ``PublicRows.checked_pack,
    ``PublicRows.once,
    ``PublicRows.support,
    ``PublicRows.shift_eq,
    ``PublicRows.display_eq,
    ``PublicLabels.paid_iff_bill,
    ``Display.total_small,
    ``PublicHead.row_iff,
    ``Edges.row_iff,
    ``Register.join,
    ``Register.output_eq,
    ``Register.listed,
    ``Regroup.decode,
    ``Regroup.encode,
    ``PublicLabels.billed_iff,
    ``PublicLabels.raised_le,
    ``PublicLabels.honest_iff,
    ``PublicLabels.checks_iff,
    ``PublicLabels.row_keys,
    ``RingHost.near_easy,
    ``RingHost.test_order,
    ``RingHost.near_rev,
    ``PublicLabels.Sized.row_emits,
    ``PublicLabels.Sized.request_emits,
    ``PublicLabels.Sized.entry_small,
    ``Separator.RankSep.sites_card,
    ``Separator.RankSep.name_site,
    ``Separator.RankSep.scope_eq,
    ``Separator.RankSep.packets,
    ``Display.Sent.key,
    ``Display.Sent.other_name,
    ``Display.Sent.file,
    ``Display.rankFee_emits,
    ``Display.admissible,
    ``RankInput.scope_eq,
    ``Pattern.ranksOfDisplay,
    ``short_link,
    ``RingHost.assemble_gates,
    ``RingHost.Front.host_slab,
    ``RingHost.Front.total,
    ``RingHost.Front.count,
    ``RingHost.Front.cards,
    ``RingHost.Bus.Run.unique,
    ``RingHost.Bus.Run.connected,
    ``RingHost.Bus.Run.limited,
    ``RingHost.Network.joinCables_limited,
    ``RingHost.Bus.Snapshot.pair,
    ``RingHost.Bus.Snapshot.deal_records,
    ``RingHost.Bus.records_inj,
    ``PublicHead.pay_iff,
    ``PublicHead.external_fast,
    ``PublicHead.checked_deal,
    ``sharp_listing,``uniform_listing,``Host.scoreAt,``RingHost.reading,
    ``RingHost.verifier_digits,
    ``RingHost.public_input,
    ``RingHost.verifier_unit,
    ``RingHost.verifier_count,
    ``RingHost.wire_injective,
    ``RingHost.unique_wire,
    ``RingHost.all_inputs,
    ``Host.Sim.Session.score_pinCounts,
    ``Host.shift_output,
    ``RingHost.same_address,
    ``RingHost.connected_const,
    ``Assembled.exact_sites,
    ``Assembled.stamped_injective,
    ``Assembled.cut_stamp,
    ``Assembled.linked,
    ``Selected.stamp_back,
    ``PublicHead.requests_card]
  for n in required do
    unless visited.contains n do throwError "required dependency missing: {n}"
    logInfo m!"reached {n}"
  for n in [``initial,``back] do
    let some info := env.find? n | throwError "missing {n}"
    unless info.getUsedConstantsAsSet.contains ``run do throwError "expected direct call missing in {n}"
  let blocked := [`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemble_gates,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_count,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_limited,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLight.checks_iff,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLight.CountGrant.counts_iff,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLight.entry_small,
    `sorryAx,`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.front,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.CanJoin,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.impossible,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.failures_of_join,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.paired_calls,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.grouped,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.of_two_cuts,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Bounded,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Ready.twoCuts]
  for n in blocked do
    if visited.contains n then throwError "forbidden dependency: {n}"
  let absent := [`RH.Tensor.Regroup.Branches,`RH.Tensor.Regroup.Counts,
    `RH.Tensor.Simulation.PhaseA,`RH.Tensor.Simulation.PhaseABus,`RH.Tensor.Simulation.PhaseALoom,
    `RH.Tensor.Simulation.PhaseAWeave,`RH.Tensor.Diagonal.Final,`RH.Tensor.Separation.SeparatorFast,
    `RH.Tensor.Separation.SeparatorGraded,`RH.Tensor.Separation.SeparatorMeso,
    `RH.Tensor.Separation.SeparatorNumeric,`RH.Tensor.Simulation.PhaseALoomHost,
    `RH.Tensor.Simulation.PhaseASpeed,`RH.Tensor.Simulation.PhaseBOutput,
    `RH.Tensor.Simulation.PhaseBProfile,`RH.Tensor.Simulation.PhaseBRows,
    `RH.Tensor.Simulation.PhaseBSlabs]
  for n in absent do
    if env.header.moduleNames.contains n then throwError "stale import: {n}"
  for n in [``sharp_listing,``RingHost.assemble_gates,``RingHost.verifier_fast,``failures,``Switch.regroup,``compilePublic,``inputFailures,
      ``Certified.Derivation.initial,``OAI.NumberTheory.ExtendedRiemannHypothesis.stock] do
    for a in ← Lean.collectAxioms n do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"
  for n in blocked do
    if n != `sorryAx then logInfo m!"excluded {n}"
  logInfo m!"{localCount} station and regrouping declarations in {modules.toList.length} modules. Checked {required.length} reachable names, {blocked.length} exclusions, {absent.length} removed imports."
end EntryAudit
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
