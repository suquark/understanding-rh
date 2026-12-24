import RH.Geometry.Reflection.Lanes.IceTag
import RH.Bounds.Cold.IceWidth
import RH.Bounds.Upper.ChillFull
import RH.Bounds.Demand.DemandExpose
import RH.Coefficients.Grading.FromGlobal
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Check the integer selector on its support, then the order in which the price
comparisons become available. The coefficient field never enters the selector. -/
open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Certified.Watch Certified.RationalRead.LocalBound.FiniteDemand

namespace SharingCheck

/-- On the required affine equation the local weights sum exactly
to the squared discrepancy, before any reduction in the ground field. -/
theorem square_sum {E : Type} {m : ℕ} (h : E → Fin m) (x : E × PlanarPrice.Cards m)
    (ok : ∑ i, PlanarPrice.digits h i x = PlanarPrice.aim m) :
    (∑ i, PlanarPrice.cost h i x) = ((x.2.2.val:ℤ)-(h x.1).val)^2 :=
  PlanarPrice.gap h x ok

/-- Either condition alone lets a wrong triple through. Even together the
conditions must use integers: the squared discrepancy can vanish mod 2. -/
theorem reject :
    let h := fun _ : Unit => (0 : Fin 3)
    let x : Unit × PlanarPrice.Cards 3 := ((), (2,0),2)
    let y : Unit × PlanarPrice.Cards 3 := ((), (1,0),0)
    (∑ i,PlanarPrice.digits h i x) = PlanarPrice.aim 3 ∧
    (∑ i,PlanarPrice.cost h i x) = 4 ∧ (∑ i,PlanarPrice.cost h i x) % 2 = 0 ∧
    (∑ i,PlanarPrice.digits h i y) ≠ PlanarPrice.aim 3 ∧
    (∑ i,PlanarPrice.cost h i y) = 0 ∧
    ¬PlanarPrice.keep h x ∧ ¬PlanarPrice.keep h y := by
  simp [PlanarPrice.keep,PlanarPrice.cost,PlanarPrice.aim,PlanarPrice.digits,Fin.sum_univ_succ]

/-- Every free value of the original wire survives with the copied letter.
No other triple survives, for any alphabet and any original table. -/
theorem exact_filter {E : Type} {m : ℕ} (h : E → Fin m) (x : E × PlanarPrice.Cards m) :
    (∑ i,PlanarPrice.digits h i x) = PlanarPrice.aim m ∧
      (∑ i, PlanarPrice.cost h i x) = 0 ↔
      ∃! z : E × Fin m, PlanarPrice.introduce h z = x := by
  rw [←PlanarPrice.accept]
  constructor
  · intro e
    refine ⟨(x.1,x.2.1.1),Prod.ext rfl (Prod.ext (Prod.ext rfl e.2) e.1.symm),?_⟩
    intro z eq
    exact Prod.ext (congrArg (fun x : E × PlanarPrice.Cards m => x.1) eq) (congrArg (fun t : E × PlanarPrice.Cards m => t.2.1.1) eq)
  · rintro ⟨z,rfl,_⟩
    exact ⟨rfl,rfl⟩

namespace Perimeter
open Flat PlanarPrice
open scoped Classical RealInnerProductSpace

noncomputable section

def O : Plane := !₂[0,0]
def A : Plane := !₂[3,0]
def B : Plane := !₂[3,4]
def C : Plane := !₂[9,0]
def D : Plane := !₂[3,8]
def E : Plane := !₂[0,6]
def old : Finset Plane := {O,B,D,E}

def path : Frame old where
  h p := p 0
  y p := p 1
  repr g := ⟨g 0,g 1,0,by intro v; simp [PiLp.inner_apply,Fin.sum_univ_two]⟩
  x t := !₂[t,0]
  hx _ := by simp
  yx _ := by simp
  start := 0
  contact := by simp [old,O]
  above v hv := by
    simp [old] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> norm_num [O,B,D,E]
  nearest v hv := by
    simp [old] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> norm_num [O,B,D,E]

theorem angles : 0 ∈ path.win B ∧ 3 ∈ path.win B ∧
    3 ∈ path.win D ∧ 9 ∈ path.win D := by
  norm_num [Frame.win,Frame.slope,path,old,O,B,D,E]

theorem costs : perim3 O B A - dist O B = 1 ∧ perim3 A D C - dist A D = 4 ∧
    5 < perim3 O D C - dist O D := by
  have h : Real.sqrt 73 < 9 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [perim3,EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, O,A,B,C,D]
  rw [
    show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 25 = 5 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 36 = 6 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 64 = 8 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 81 = 9 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num,
    show Real.sqrt 100 = 10 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  refine ⟨by norm_num,by norm_num,?_⟩
  linarith only [h]

theorem change : width (insert C old) - width old = 5 := by
  have first := (path.step (t:=0) (u:=3) (b:=B) le_rfl (by norm_num)
    (by simp [old]) angles.1 angles.2.1).exact_gain
  have second := (path.step (t:=3) (u:=9) (b:=D) (by rw [show path.start = 0 from rfl]; norm_num)
    (by norm_num) (by simp [old]) angles.2.2.1 angles.2.2.2).exact_gain
  change width (insert A old) - width (insert O old) = perim3 O B A - dist O B at first
  change width (insert C old) - width (insert A old) = perim3 A D C - dist A D at second
  rw [Finset.insert_eq_of_mem (by simp [old] : O ∈ old),costs.1] at first
  rw [costs.2.1] at second
  linarith

end
end Perimeter

/-- Positive paths use proof bodies. Exclusions also inspect declaration types,
including the constructors of any inductive types used by a proof. -/
private def reach (env : Environment) (root : Name) (full : Bool) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `sorryAx then throwError "unproved step under {root}"
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`RH).isPrefixOf m do continue
    let some c := env.find? n | throwError "unknown declaration {n}"
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial dependency {n}"
    let key := privateToUserName n
    found := found.insert key
    if (`Certified.Watch.MidCopy).isPrefixOf key || (`CycleLayer).isPrefixOf key ||
       (`EqualRadius).isPrefixOf key then throwError "retired proof {key} under {root}"
    let value := c.value? (allowOpaque := true)
    match c with
    | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
      if value.isNone then throwError "missing body of {n}"
    | .axiomInfo _ => throwError "project axiom {n}"
    | _ => pure ()
    let refs := if full then c.getUsedConstantsAsSet else
      (value.map Expr.getUsedConstantsAsSet).getD {}
    for k in refs do
      unless seen.contains k do todo := todo.push k
  return found

private def verify (root : Name) (required : List Name) (blocked : List Name := [])
    (types : List Name := []) : CoreM Unit := do
  let env ← getEnv
  let some info := env.find? root | throwError "unknown root {root}"
  if (info.value? (allowOpaque := true)).isNone then throwError "missing body {root}"
  let proof ← reach env root false
  let all ← reach env root true
  for n in required do
    unless proof.contains n do logError m!"missing proof path {root} to {n}"
  for n in types do
    unless info.type.getUsedConstantsAsSet.contains n do
      logError m!"missing explicit type dependency {root} to {n}"
  for n in blocked do
    if all.contains n then logError m!"premature dependency {root} to {n}"
  for a in ← Lean.collectAxioms root do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected axiom {a} at {root}"
  logInfo m!"{root} checked {proof.size} with bodies alone, {all.size} including types, {required.length} required proof links, {types.length} interface checks and {blocked.length} exclusions"

set_option maxHeartbeats 130000000 in
run_meta do
  let env ← getEnv
  for m in [`RH.Geometry.Sharing.Powers.CopyRate,`RH.Geometry.Sharing.Powers.RowCopy,
            `RH.Geometry.Sharing.Powers.PowerWidth, `RH.Geometry.Sharing.Powers.Shell,
            `RH.Tensor.Wires.Triangle, `RH.Tensor.Wires.EqualRadius,
            `RH.Geometry.Sharing.Bounds.CopyEndpoint, `RH.Geometry.Sharing.Bounds.CopyMiddle,
            `RH.Geometry.Sharing.Bounds.CopyMix, `RH.Geometry.Sharing.Bounds.CopyTriangle] do
    if env.header.moduleNames.contains m then throwError "obsolete import {m}"
  for n in [`Certified.Watch.Width.grow,
            `Certified.Watch.Width.bounds, `Certified.Watch.Width.increment,
            `Certified.Watch.Width.Reading.cycle, `Certified.Watch.Width.Reading.triangle,
            `Certified.Watch.MidCopy.endpoint, `Certified.Watch.MidCopy.increment,
            `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.radon_small,
            `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Retains.gain,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.header_bound,
            `Certified.Watch.Width.alone,
            `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.chain,
            `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame,
            `OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step,
            `TriangleLayer.unique,`TriangleLayer.pull,`TriangleLayer.block,`TriangleLayer.cost,
            `SquareCopy.agree,
            `SquareCopy.count,
            `SquareCopy.mark,
            `SquareCopy.solve,
            `SquareCopy.tag,
            `SquareCopy.ticket_card,
            `SquareCopy.transfer_raw,
            `SquareCopy.orthogonal,
            `SquareCopy.contract,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.read_wires,
            `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.header_upper,
            `Certified.Watch.Width.attach_shared,
            `Certified.Watch.Direct.attached,
            `Certified.Watch.Direct.live,
            `Certified.Watch.Direct.packet,
            `Certified.Watch.Direct.compensate,
            `Certified.Watch.Direct.increment,
            `Certified.Watch.Direct.reveal,
            `Certified.Watch.Direct.reveal_on] do
    if env.contains n then throwError "old declaration in import closure {n}"

  let late := [``Width.upper,``Width.lower,``trial_label,``trial_binary,``Direct.trial_table,
    ``TrivialFamily.column,``Visit.Sheet.family,``Ice.table,``Ice.exact_header]
  let noWidth := [``Flat.width,``Cell.width,``PlanarPrice.gain,``Width.exposure_of_copy,
    ``Width.Gain,``Width.Reading] ++ late
  let noIntegral := [`OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.taps,`OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.cost_extrude_by,`ArcCost.radial_bound,`ArcCost.finite_hinge_bounds,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.scalar_gap,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook.copy_row,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.shiftedSupport_gap]
  -- Each elementary step reads two old sites and one new site.
  let localSteps := [``PlanarPrice.selector,``PlanarPrice.keep_top,``PlanarPrice.integer_test,
    ``PlanarPrice.charge_polynomial,``PlanarPrice.recover,``PlanarPrice.locality,
    ``PlanarPrice.weight_total,``PlanarPrice.triangle,``PlanarPrice.gap,``PlanarPrice.accept,
    ``PlanarPrice.saved,``Family.binary_tax,``Family.square_count,``Family.view_pow,
    ``Family.view_prod,``Family.view_ires,``Ground.combine]
  verify ``PlanarPrice.pair localSteps (``Width.coarseFamily :: (noWidth ++ noIntegral))
  verify ``Width.coarseFamily
    [``Width.star_label,``Width.coarse_rows,``Width.coarse_bounds,``trial_ask,``trial_wire]
    (``PlanarPrice.pair :: (noWidth ++ noIntegral))
  let plane := [``PlanarPrice.pair,``PlanarPrice.grow,``PlanarPrice.inside,``PlanarPrice.outside,
    ``PlanarPrice.Frame.chain,``PlanarPrice.Frame.increment,``PlanarPrice.Chain.apply]
  verify ``PlanarPrice.gain (plane ++ localSteps) (``Width.coarseFamily :: (late ++ noIntegral))
  verify ``Width.trial_exposure
    ([``Width.coarseFamily,``Width.star_label,``Width.exposure_of_copy,
     ``PlanarPrice.gain] ++ plane ++ localSteps)
    (``Width.gain_of_exposure :: ``Width.Gain :: (late ++ noIntegral))
  verify ``Width.gain_of_exposure [``seen_copies] late
  let base := [``Width.Reading.wire, ``Direct.Products.res, ``Raw.edge_label, ``Raw.label_drop]
  let outside := [``trial_label,``Ice.exact_header,``Width.trial_exposure,``Width.Reading.mix]
  verify ``Width.upper (``Flat.Cap.width_pair :: base)
    (``Width.lower :: outside) [``Width.Gain, ``Width.Reading]
  verify ``Width.lower (base ++ [`Certified.Watch.Width.long_segment,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.finite_excess])
    (``Width.upper :: outside) [``Width.Gain, ``Width.Reading]
  verify ``trial_label [``Width.trial_exposure, ``Width.gain_of_exposure, ``Width.trial_reading,
    ``Width.upper, ``Width.lower, ``trial_rename] [``trial_binary, ``Ice.table, ``TrivialFamily.column]
  verify ``Direct.trial_table [``Width.trial_exposure,``trial_label,``Width.trial_reading,``trial_blend]
  verify ``Local.calibrated [``Local.prices]
    [``Width.Reading,``Width.upper,``Width.lower,``Ice.width_reading,``Ice.table] [``Headers]
  verify ``TrivialFamily.column [``Local.calibrated,``TrivialFamily.headers,``trial_label,``trial_blend]
    [``Visit.Sheet.family,``Ice.width_reading,``Ice.table]
  verify ``Visit.Sheet.family [``Local.calibrated,``Visit.Sheet.headers,``Visit.Sheet.under_residue,
    ``Visit.Sheet.recover,``Probe.base,``trial_label,``Width.trial_exposure]
    [``Ice.width_reading,``Ice.exact_header,``Ice.table]
  verify ``Ice.width_reading [``Family.convexWithin,``Ice.score_price] late
  verify ``Ice.copying ([``Width.exposure_of_copy,``PlanarPrice.gain] ++ plane ++ localSteps) (late ++ noIntegral)
  verify ``Ice.exact_header [``Ice.copying,``Width.gain_of_exposure,``Width.upper,
    ``Width.lower,``Ice.width_reading] [``Ice.table,``trial_label]
  verify ``Ice.table [``Ice.copying,``Ice.width_reading,``Ice.exact_header,
    ``Width.upper,``Width.lower,``Family.convexWithin]
  verify ``Direct.reveal_cell [``Direct.exposure,``Direct.Table.expose,``Direct.Table.toReading,``Width.Reading.mix]
  verify ``LocalMirror.IceLane.lower_tag [``Direct.exposure,``Direct.Table.expose,
    ``Ice.table,``Ice.copying,``PlanarPrice.accept]

end SharingCheck

#print axioms SharingCheck.square_sum
#print axioms SharingCheck.reject
#print axioms Local.calibrated
#print axioms TrivialFamily.column
#print axioms Visit.Sheet.family
#print axioms Ice.width_reading
#print axioms Ice.table
#print axioms Ice.copying
#print axioms Ice.exact_header
#print axioms SharingCheck.exact_filter
#print axioms SharingCheck.Perimeter.costs
#print axioms SharingCheck.Perimeter.change
#print axioms PlanarPrice.selector
#print axioms PlanarPrice.triangle
#print axioms PlanarPrice.pair
#print axioms PlanarPrice.Frame.chain
#print axioms PlanarPrice.gain
#print axioms Width.coarseFamily
#print axioms Width.trial_exposure
#print axioms Width.gain_of_exposure
#print axioms Width.upper
#print axioms Width.lower
#print axioms trial_label
#print axioms Width.Reading.mix
#print axioms Direct.exposure
#print axioms Direct.reveal_cell
#print axioms LocalMirror.IceLane.lower_tag
#print axioms TrivialFamily.headers
#print axioms Visit.Sheet.headers
