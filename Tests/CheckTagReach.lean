import RH.Digits.Multiplicity.WeightTag
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/- Pin the five scalar-row interfaces and track the final local multiplier.
Zero now requires an ordinary read of the multiplier. This audit follows theorem bodies as well as statement dependencies. -/
open Lean UniformDigits
set_option maxHeartbeats 3500000 in
run_cmd do
  let env ← getEnv
  let endpoints : Array (Name × UInt64) := #[
    (``Weight.Tag.Held.at_target,1053311780),(``Weight.Tag.Held.times_local,2468543906),
    (``Weight.Tag.Held.weighted,3588532714),(``Weight.Tag.Held.core_gain,1471315074),
    (``Weight.Fan.Table.on_target,4117892646)]
  for (n,ht) in endpoints do
    let some c := env.find? n | throwError "missing endpoint {n}"
    unless c.type.hash == ht do throwError "changed type of {n}, found {c.type.hash}"
  let retired := #[`OneBox.Params.X,`OneBox.Params.V,`OneBox.Params.shift_add,`OneBox.Params.plus_step,`OneTag.Frame.plus_step,
    `OneTag.Marked.add,`OneTag.Marked.mul_plus,`Weight.Tag.MarkedRow,
    `Weight.Tag.MarkedRow.step,`Weight.Tag.MarkedRow.iterate,
    `Tape.iter,`Tape.step,`Tape.iter_succ,`Tape.iter_zero,
    `Tape.action_affine_pow,`Tape.source_poly,`Tape.remove,`Weight.Tag.Held.times_bit,
    `OneTag.Marked.preserve,`OneTag.Marked.term,`OneTag.Letters.step,
    `OneTag.Frame.advance_A,`OneTag.Frame.back_A,`OneTag.Frame.advance_L,
    `OneTag.Frame.back_L,`OneTag.Frame.mono,`OneBox.Params.B_mono,
    `OneBox.Params.step_nonneg,`OneBox.Params.upper_nonneg]
  for n in retired do
    if env.contains (`UniformDigits ++ n) then throwError "retired declaration still imported {n}"
  let root := ``Weight.Fan.Table.on_target
  let mut todo := #[root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing reference {n}"
    let some h := env.getModuleIdxFor? n | continue
    let src := env.header.moduleNames[h.toNat]!
    unless (`RH.Digits).isPrefixOf src || src == `Binomial do continue
    if c.isPartial || c.isUnsafe then throwError "non-total declaration {n}"
    if [`RH.Digits.Multiplicity.OneBox,`RH.Digits.Multiplicity.OneTag,`RH.Digits.Multiplicity.WeightTagRows].contains src then
      logInfo m!"live {src} {n}"
    for d in c.type.getUsedConstantsAsSet.toList do
      unless seen.contains d do todo := todo.push d
    if let some body := c.value? (allowOpaque := true) then
      for d in body.getUsedConstantsAsSet.toList do
        unless seen.contains d do todo := todo.push d
  for n in #[``OneBox.Params.target_row,``OneTag.Frame.step,``OneBox.Params.step_bounds,
      ``RowGrid.advance,``RowGrid.target,
      ``OneTag.Marked.read,``OneTag.Marked.increment,``Weight.Tag.Held.remove,
      ``BinomialRow.mix_mix,``BinomialRow.mix_eq,``BinomialRow.part,
      ``Weight.Tag.Held.mark,``Weight.Tag.Held.residual] ++ endpoints.map (·.1) do
    unless seen.contains n do throwError "inactive expected declaration {n}"
  for a in ← Lean.collectAxioms root do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"{endpoints.size} interface types checked. {retired.size} retired names absent."

#print axioms OneTag.Marked.increment
#print axioms Weight.Tag.Held.at_target
#print axioms Weight.Tag.Held.times_local
#print axioms Weight.Fan.Table.on_target
