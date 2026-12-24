import RH.Geometry.Approximation.SphereCover
import RH.Geometry.Approximation.Sandwich
import RH.Geometry.Approximation.Offers
import RH.Geometry.Integration.Quote
import Lean.Elab.Command
import Lean.Util.FoldConsts

open Lean Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)

example {f : PL} {t : ℝ} (h : Flat f) (ht : 0 < t) :
    ∀ ε > 0, ∃ u ∈ offers t f, ∃ l ∈ offers t (-f), u + l ≤ ε :=
  finite_hinge_bounds h ht

example {f : PL} {t : ℝ} (h : Flat f) (ht : 0 < t) :
    quote t (-f) = -quote t f := h.quote_neg ht

open SphereGrid in
example {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) {n : ℕ} (hn : (16/δ)^2 ≤ n) :
    0 < n ∧ Fine n δ := quadrature hδ h hn

open SphereGrid in
example (n : ℕ) (x : ℝ) : ∃ z : ℤ, snap n x = z / (n:ℝ) := by
  unfold snap
  split
  · exact ⟨-(⌊|x| * n⌋₊ : ℤ),by push_cast; ring⟩
  · exact ⟨(⌊|x| * n⌋₊ : ℤ),by push_cast;ring⟩

open SphereGrid in
example {a d δ : ℝ} {Y : Plane} {n : ℕ} (ha : 0 < a) (had : a ≤ d) (hy : 4*d ≤ ‖Y‖)
    (hδ : δ ≤ a) (hY : ‖Y‖*δ ≤ a*a) (ha₁ : a ≤ 1) (hn : 0 < n) (m : Fine n δ)
    (P : Plane) (hp : a < ‖P‖) :
    |bump d ‖P-Y‖ - table n (trial a d Y P)| ≤ 8*((5+16/‖Y‖)*a*‖P‖) :=
  trial_error ha had hy hδ hY ha₁ hn m P hp

/-- Traverse project definitions and theorem bodies after the local rebuild. -/
def sineClosure (env : Environment) (root : Name) : Elab.Command.CommandElabM NameSet := do
  let mut seen := ({} : NameSet)
  let mut queue := #[root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if n == `sorryAx then throwError "unproved dependency"
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`RH).isPrefixOf mod do continue
    let some info := env.find? n | throwError "missing declaration {n}"
    let mut deps := info.type.getUsedConstantsAsSet
    if let some body := info.value? (allowOpaque := true) then
      deps := deps.union body.getUsedConstantsAsSet
    for dep in deps do queue := queue.push dep
  return seen

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let root := ``finite_hinge_bounds
  let tested ← sineClosure env root

  let localSteps := ["OAI.NumberTheory.ExtendedRiemannHypothesis.offers_of_tables"]
  let pre := "_private.RH.Geometry.Approximation.Sandwich.0."
  for s in localSteps do
    unless tested.toList.any (fun n => n.toString == pre++s) do throwError "missing step {s}"
  let required := [
    ``ArcCost.arc_total, ``ArcCost.charge_total, ``ArcCost.climb,
    ``BoseMeasure.pays_buffer, ``SegmentEstimate.rise, ``SphereGrid.Fine.error,
    ``SphereGrid.Fine.lower, ``SphereGrid.Mean.arc_zero, ``SphereGrid.Mean.inside,
    ``SphereGrid.Mean.positive, ``SphereGrid.Signed.average, ``SphereGrid.Signed.displaced,
    ``SphereGrid.Signed.sum, ``SphereGrid.Signed.trial, ``SphereGrid.at_center,
    ``SphereGrid.box_card, ``SphereGrid.bump_bound, ``SphereGrid.change,
    ``SphereGrid.close_sample, ``SphereGrid.draw_error, ``SphereGrid.eval,
    ``SphereGrid.final_cost, ``SphereGrid.gate_close,
    ``SphereGrid.item, ``SphereGrid.local_average, ``SphereGrid.local_error,
    ``SphereGrid.log_cap, ``SphereGrid.mass_dist, ``SphereGrid.mass_error,
    ``SphereGrid.mass_origin, ``SphereGrid.mass_support, ``SphereGrid.mesh_upper,
    ``SphereGrid.mid, ``SphereGrid.near, ``SphereGrid.near_zero,
    ``SphereGrid.node, ``SphereGrid.node_bounds, ``SphereGrid.normalized,
    ``SphereGrid.piece, ``SphereGrid.quadrature, ``SphereGrid.ready_flat,
    ``SphereGrid.sampled_zero, ``SphereGrid.shared, ``SphereGrid.shift_mass,
    ``SphereGrid.small_gate, ``SphereGrid.small_scale, ``SphereGrid.snap,
    ``SphereGrid.snap_bounds, ``SphereGrid.strip, ``SphereGrid.trial_error]
  for n in required do
    unless tested.contains n do throwError "missing step {n}"
  -- The same guarded grid must be used in the constructed table and its estimate.
  let edges : List (Name × List Name) := [
    (root, [``SphereGrid.ready_flat]),
    (``SphereGrid.ready_flat, [``SphereGrid.normalized, ``SphereGrid.shared,
      ``SphereGrid.final_cost, ``SphereGrid.draw_error]),
    (``SphereGrid.normalized, [``SphereGrid.mass_origin, ``SphereGrid.mass_dist,
      ``SphereGrid.mass_support, ``SphereGrid.near]),
    (``SphereGrid.mass_dist, [``SphereGrid.bump_bound]),
    (``SphereGrid.draw_error, [``SphereGrid.local_error, ``SphereGrid.mass_error, ``SphereGrid.near_zero]),
    (``SphereGrid.shared, [``SphereGrid.quadrature, ``SphereGrid.Signed.trial, ``SphereGrid.at_center,
      ``SphereGrid.small_scale, ``BoseMeasure.pays_buffer]),
    (``SphereGrid.at_center, [``SphereGrid.sampled_zero, ``SphereGrid.trial_error]),
    (``SphereGrid.Signed.trial, [``SphereGrid.Signed.displaced, ``SphereGrid.Signed.average]),
    (``SphereGrid.trial_error, [``SphereGrid.local_average,
      ``SphereGrid.item, ``SphereGrid.Fine.error]),
    (``SphereGrid.Fine.error, [``SphereGrid.Fine.lower]),
    (``SphereGrid.Fine.lower, [``SphereGrid.mesh_upper, ``SphereGrid.node_bounds]),
    (``SphereGrid.item, [``SphereGrid.strip, ``SphereGrid.gate_close]),
    (``SphereGrid.gate_close, [``SphereGrid.change]),
    (``SphereGrid.quadrature, [``SphereGrid.close_sample, ``SphereGrid.node_bounds]),
    (``SphereGrid.node_bounds, [``SphereGrid.snap_bounds]),
    (``SphereGrid.strip, [``SphereGrid.Mean.inside]),
    (``SphereGrid.Mean.inside, [``SphereGrid.Mean.positive]),
    (``SphereGrid.Mean.positive, [``ArcCost.charge_total, ``ArcCost.arc_total]),
    (``SphereGrid.local_average, [``SphereGrid.eval, ``SphereGrid.Mean.positive])]
  for (caller,steps) in edges do
    let some info := env.find? caller | throwError "missing declaration {caller}"
    let some proof := info.value? (allowOpaque := true) | throwError "missing proof {caller}"
    let body := proof.getUsedConstantsAsSet
    for n in steps do
      unless body.contains n do throwError "{caller} does not use {n} directly"
  let mut count : Nat := 0
  for n in tested do
    if n.toString.startsWith pre then count := count+1
    if [`SphereGrid.five, `SphereGrid.tent, `SphereGrid.tent_mean, `SphereGrid.tent_pair].contains n then
      throwError "retired symmetric expansion {n}"
    if n.toString.contains "FiveHinges" || n.toString.contains "FinitePlane" ||
        n.toString.contains "ShiftedBand." || n.toString.contains "MeshCircle." ||
        n.toString.contains "MeshFourier." || n.toString.contains "CauchyGrid." ||
        n.toString.contains "GridQuote." || n.toString.contains "RiemannHypothesis.riemannHypothesis"
      then throwError "unexpected dependency {n}"
  let total := required.length + localSteps.length
  logInfo m!"{root} has {count} private local dependencies and all {total} checkpoints"
  for n in [``Flat.upper,``Flat.quote_add,``Flat.quote_neg,``ArcCost.radial_bound] do
    let path ← sineClosure env n
    unless path.contains root do throwError "new theorem absent in {n}"
    if n != ``Flat.upper then
      unless path.contains ``ArcCost.Allowance.monotone do throwError "missing monotonicity in {n}"
    if n == ``ArcCost.radial_bound then
      unless path.contains ``ArcCost.Allowance.paid do throwError "missing radial comparison"
    logInfo m!"{n} uses {root}"

#print axioms finite_hinge_bounds
#print axioms Flat.upper
#print axioms Flat.quote_add
#print axioms Flat.quote_neg
#print axioms ArcCost.radial_bound
