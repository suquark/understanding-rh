import Tests.Support.Calibrated
import RH.Prices.Fractions.ScaleSubset
import RH.Coefficients.Family.SectorFamilyReturn
import Lean.Elab.Command
import Lean.Util.FoldConsts

namespace InsertRows.Uniform.Regular
open Filter OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] {G : Filter (Row K)} [G.NeBot] (h : Regular G)

theorem family_length (w : Row K) (v : Plane) :
    h.family.length w 0 v = length w v := rfl

end InsertRows.Uniform.Regular

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable (hv : IsNonarchimedean v)
include hv

theorem see_two (a b : Plane) (J : Type) [Finite J] [Nonempty J] {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |r.see (View.copies {a,b} (id : J → J)) 1 u - r.length u a b * log (Nat.card J)| ≤ δ := by
  filter_upwards [r.see_two_money hv a b J, r.wired a b J hd] with u p q
  rw [p]
  rw [r.on_id] at q
  exact q

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family

open Lean Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window BoseInsertion
open InsertRows.Uniform

-- The two old readings have a literally constant distance.
example {K : Subfield ℂ} [NumberField K] (Z : Certified.Kit K) :
    (Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily.column Z).Calibrated := by
  rfl
example {K : Subfield ℂ} [NumberField K] (Z : Certified.Kit K) {Ω : Type*}
    {G : Filter Ω} (row : Ω → Envelope.Unified.Row K)
    (proj : Filter.map row G = Certified.RationalRead.LocalBound.FiniteDemand.plus Z) :
    (Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily.along Z row proj).Calibrated := by
  rfl

-- The one-row price of a translated power reads this row's displacement.
example {K : Type} [Field K] {G : Filter (Row K)} [G.NeBot] (h : Regular G)
    (c d : Pair) (hd : d.b < 0) :
    (h.family.integerModel (trivAV_ultra K)).scalar c (fun _ : Unit => c+d) =
      Panel.showRows G (fun _ : Unit => fun u => Graded.Word.wireValue (length u d.site) d.b) := by
  simpa only [Family.integerModel,div_one,h.family_length] using
    (h.family.integerModel (trivAV_ultra K)).wire_rows _ h.family.variableWire c d hd

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let root := ``InsertRows.Uniform.Regular.subset_law
  let require := [``InsertRows.Uniform.Regular.family, ``InsertRows.Uniform.Regular.intrinsic,
    ``Intrinsic.of_sheet,``Intrinsic.row_bounds,``Intrinsic.local_rows,``Intrinsic.binary,
    ``Intrinsic.label_bound,``Certified.Kit.LocalSheet.Dynamic.label_close,
    ``Certified.Kit.LocalSheet.Dynamic.edge_scaled,
    ``Family.subset_law,``Family.integerModel,``Family.variableWire,``Family.wired,
    ``Cook.compare_subsets,``Cook.intrinsic,``Cook.wire_rows,``Cook.compare_selections,
    ``Bose.fire_model_wire_rows,``Graded.heat_value_rows]
  let denied := [``Family.fixedWire,``Graded.heat_value,``Bose.fire_model_wire,
    ``Flat.width,``Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily.column,
    ``Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily.along,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.intrinsic_fixed,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.scalar_gap,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.copy_row,
    `PlanarPrice.pair, `PlanarPrice.gain,
    `Certified.Watch.Width.trial_exposure, `Certified.Watch.trial_label]
  let mut seen : NameSet := {}
  let mut queue := #[root]
  let mut cursor := 0
  let mut count : Nat := 0
  while cursor < queue.size do
    let n := queue[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`RH).isPrefixOf mod do continue
    count := count + 1
    let some decl := env.find? n | throwError "missing declaration {n}"
    let mut deps := decl.type.getUsedConstantsAsSet
    if let some body := decl.value? (allowOpaque := true) then
      deps := deps.union body.getUsedConstantsAsSet
    for dep in deps do
      if dep == `sorryAx then throwError "unproved step in {n}"
      queue := queue.push dep
  for dep in require do
    unless seen.contains dep do throwError "missing step {dep}"
  for dep in denied do
    if seen.contains dep then throwError "circular path to {dep}"
  logInfo m!"{root}: {count} RH declarations, {require.length} required and {denied.length} excluded"

#print axioms Intrinsic.binary
#print axioms Intrinsic.label_bound
#print axioms Intrinsic.local_rows
#print axioms Intrinsic.row_bounds
#print axioms InsertRows.Uniform.Regular.family
#print axioms Family.graded_transform
#print axioms Family.convexWithin
#print axioms Family.see_two
#print axioms Cook.wire_rows
#print axioms InsertRows.Uniform.Regular.subset_law
#print axioms Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily.along
