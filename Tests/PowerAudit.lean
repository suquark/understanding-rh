import Supplement.Counting.Uniform
import Lean.Util.FoldConsts
open Lean TensorBlocks
#print axioms TensorBlocks.single_iff_uniform
#check TensorBlocks.all_images
#check TensorBlocks.short_rat
#check TensorBlocks.short_finite
set_option maxHeartbeats 60000000 in
private def inspectRoot (root : Name) (mandatory forbidden : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut q := #[root]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !q.isEmpty do
    let n := q.back!
    q := q.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `RiemannHypothesis || n == `sorryAx then throwError "Forbidden {n}"
    let some c := env.find? n | throwError "missing {n}"
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial {n}"
    let mut deps := c.type.getUsedConstantsAsSet
    match c with
    | .axiomInfo _ =>
      unless [`propext,`Classical.choice,`Quot.sound].contains n do throwError "axiom {n}"
      axs := axs.insert n
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      let some b := c.value? (allowOpaque:=true) | throwError "missing body {n}"
      deps := deps.union b.getUsedConstantsAsSet
    | _ => _root_.Pure.pure ()
    for m in deps.toList do
      unless seen.contains m do q := q.push m
  for n in mandatory do
    unless seen.contains n do throwError "required {n}"
  for n in forbidden do
    if seen.contains n then throwError "unexpected {n}"
  logInfo m!"{root}: {seen.size} declarations. {mandatory.length} required, {forbidden.length} excluded. Axioms {axs.toList}"

set_option maxHeartbeats 60000000 in
run_cmd do
  inspectRoot ``TensorBlocks.single_iff_uniform [
    ``TensorBlocks.all_images, ``TensorBlocks.all_lengths, ``TensorBlocks.Block.fixed,
    ``TensorBlocks.Compares.tail, ``TensorBlocks.Block.tail, ``TensorBlocks.At.pad,
    ``TensorBlocks.binary_iff, ``TensorBlocks.repeat_rat, ``TensorBlocks.repeat_exact,
    ``TensorBlocks.repeat_products, ``TensorBlocks.sparse, ``TensorBlocks.parts,
    ``TensorBlocks.finite_lift, ``MeshFourier.endpoints,
    ``OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.CertifiedSpan.of_blocks,
    ``OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.CertifiedSpan.cheap]
    [`OAI.NumberTheory.Transcendence.Tensor.Dual.finite_mesh,
      `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.realize,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.inputFailures]
