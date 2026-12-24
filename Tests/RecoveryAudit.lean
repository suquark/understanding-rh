import Supplement.Recovery.RecoveryFromRH
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! The four-term calculation is downstream of the main theorem. -/
open Lean

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let roots := #[``Disk.Recovery.wave_det,
    ``Disk.Recovery.recurrence,
    ``Disk.Recovery.Near.minor,
    ``Disk.Recovery.Near.ratios,
    ``Disk.Recovery.Near.roots,
    ``Disk.Recovery.nearest,
    ``Disk.Recovery.Nearest.gap,
    ``Disk.Recovery.regular_smooth,
    ``Disk.Recovery.series,
    ``Disk.Recovery.singular_iff,
    ``Disk.Recovery.Region.estimate,
    ``Disk.Recovery.decay,
    ``Disk.Recovery.amplitude_eq,
    ``Disk.Recovery.Nearest.asymptotic,
    ``Disk.Recovery.recover_nearest,
    ``Disk.Recovery.four_coefficients,
    ``Disk.Recovery.data_at_log,
    ``Disk.Recovery.reconstruction]
  for n in roots do
    let some (.thmInfo _) := env.find? n | throwError "missing reconstruction theorem {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom at {n} = {ax}"
  logInfo m!"{roots.size} reconstruction roots checked"
  let rh := ``RampSingleBand.from_binary_tables
  let top := ``Disk.Recovery.reconstruction
  let some t := env.find? top | throwError "missing final theorem"
  let some b := t.value? (allowOpaque := true) | throwError "missing final proof"
  unless b.getUsedConstantsAsSet.contains rh do throwError "missing explicit RH hypothesis discharge"
  for root in [rh,top] do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == `sorryAx then throwError "unexpected axiom"
      let some c := env.find? n | throwError "missing definition {n}"
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx.toNat]!
        if m.toString.startsWith "Supplement.Recovery." then
          if root == rh then throwError "RH depends on {m}"
        else if root == top || !m.toString.startsWith "RH." then continue
      if c.isPartial || c.isUnsafe then throwError "non-total declaration {n}"
      for k in c.getUsedConstantsAsSet.toList do
        unless seen.contains k do todo := todo.push k
    if root == top then
      for n in [``Disk.Recovery.series,``Disk.Recovery.singular_iff,``Disk.Recovery.Near.roots,
          ``Disk.Recovery.Near.minor,``Disk.Recovery.Region.estimate,``Disk.Recovery.decay,
          ``Disk.Recovery.Nearest.asymptotic,``Disk.Recovery.recover_nearest,rh] do
        unless seen.contains n do throwError "missing step {n}"
  logInfo "RH before reconstruction"

#print axioms Disk.Recovery.reconstruction
#check Disk.Recovery.data_at_log
