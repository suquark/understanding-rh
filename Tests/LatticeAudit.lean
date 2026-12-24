import RH.Prices.Fractions.HeatMetric
import RH.Prices.Planar.FinitePlacement
import Lean.Util.FoldConsts

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis BoseInsertion Filter
open InsertRows.Uniform FiniteRoutes

theorem checked_grid {K : Type} [Field K] {G : Filter (Row K)}
    (h : Regular G) (law : SubsetLaw G length) : MetricGrid G metric := by
  refine ⟨?_,h.heat_gram law⟩
  filter_upwards [h.pseudo] with w d
  exact ⟨fun x => d.self (pt x),fun x y => d.comm (pt x) (pt y),
    fun x y z => d.triangle (pt x) (pt y) (pt z)⟩

-- The conditional theorem uses a single finite batch of all pairs for a grid.
theorem checked_batch {K : Type} [Field K] {G : Filter (Row K)}
    (h : Regular G) (law : SubsetLaw G length) (k : ℕ) (hk : 0 < k)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, ∀ x y : ↥(grid k), |metric w x y ^ 2 - gram (metric w) x y| ≤ ε :=
  eventually_all.mpr fun x => eventually_all.mpr fun y =>
    (checked_grid h law).bound k hk x y ε pos

-- The positive weights sum to q. The two meshes have the same range.
example (q k : ℕ) (hq : 0 < q) (h : q ≤ k) (hk : 16 ≤ k) :
    let δ := 1 / (k:ℝ)^2
    let n := k^3
    let C := HeatGrid.sum 1 δ n
    1 / 4 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      |HeatGrid.sum l δ n - l^2*C| ≤ 1/k ∧
      |HeatGrid.sum l (δ/q) (q*n) - l^2*C| ≤ 1/k :=
  HeatGrid.square_mesh q k hq h hk

#print axioms HeatGrid.sum_mul
#print axioms HeatGrid.on_bound
#print axioms HeatGrid.square_upper
#print axioms HeatGrid.midpoint_count
#print axioms HeatGrid.midpoint_swap
#print axioms HeatGrid.double_count
#print axioms InsertRows.Uniform.Lattice.variance
#print axioms InsertRows.Uniform.Lattice.integers
#print axioms Regular.grid_gram
#print axioms Regular.heat_gram
#print axioms checked_grid
#print axioms checked_batch

open Lean
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let needed := [``HeatGrid.midpoint_swap,``HeatGrid.midpoint_count,``HeatGrid.double_count,
    ``HeatGrid.square_mesh,``HeatGrid.square,``HeatGrid.sum_mul,``HeatGrid.on_bound,``HeatGrid.square_upper,
    ``HeatUnit.turn,``HeatUnit.turn_sum,``HeatUnit.price,``InsertRows.Uniform.Lattice.variance,
    ``InsertRows.Uniform.Lattice.Weighted,``InsertRows.Uniform.Lattice.integers,
    ``Regular.grid_gram,``Regular.heat_gram,``Regular.shift,
    ``Regular.length_scale,``Regular.length_upper,``checked_grid]
  let forbidden := [`FiniteRoutes.Chart.gram_bound,`FiniteRoutes.Chart.parallelogram,
    `FiniteRoutes.Chart.midpoint,`FiniteRoutes.Chart.quadratic,`FiniteRoutes.Chart.finite_orbit,
    `FiniteRoutes.shifted_bound,`OAI.NumberTheory.Transcendence.Tensor.WireGeometry.shifted,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.HeatPrefix.turn_sum,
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
    `RiemannHypothesis,`sorryAx]
  let mut stack := #[``checked_batch]
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "missing declaration {n}"
    if d.isUnsafe || d.isPartial then throwError "non-total {n}"
    match d with
    | .axiomInfo _ =>
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "unexpected axiom {n}"
      ax := ax.insert n
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      if (d.value? (allowOpaque := true)).isNone then throwError "no body for {n}"
    | _ => _root_.Pure.pure ()
    for c in d.getUsedConstantsAsSet.toList do
      unless seen.contains c do stack := stack.push c
  for n in needed do
    unless seen.contains n do throwError "required but missing {n}"
  for n in forbidden do
    if seen.contains n then throwError "old branch still reachable {n}"
  let bad := seen.toList.filter fun n => n.toString.contains ".Crossing." ||
    n.toString.startsWith "FiniteRoutes.Chart."
  unless bad.isEmpty do throwError "crossing or real-parameter chart names {bad.take 8}"
  logInfo m!"checked_batch reaches {needed.length} required names and none of {forbidden.length} forbidden names. No crossing or old Chart estimate. Total {seen.size} declarations. Axioms {ax.toList}."
