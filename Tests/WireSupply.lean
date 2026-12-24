import RH.Prices.WireGrid.Order.FlowCheck
import RH.Prices.WireGrid.Second.EndExclude
import Lean.Util.FoldConsts
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open FiniteStock WireTicket
open scoped Classical

-- The two sides of a comparison must use the same table. In particular
-- the distance bound is a sum over all ordered pairs. Neither proof
-- receives a positive lower bound for each separate direction.
namespace DistantAudit
variable {ι K I J : Type} [Field K] [Fintype ι]

open FiniteStock.Shifts FiniteStock.Shifts.Second
variable [Nonempty ι] {n m : ℕ} {d : Distance I}

-- The very same oriented pair may occur many times.
example {E : Type} [Fintype E] (hd : IsPseudo d) (e : E) (a b : I)
    (x y : Shifts.Index E n → I) (c : ℝ)
    (links : ∀ j, j e ≠ Fin.last n → d (y j) (x (cycle e j)) ≤ 0)
    (arms : ∀ j, j e = Fin.last n → d (x (cycle e j)) a + d (y j) b ≤ c) :
    (Fintype.card (Shifts.Index E n):ℝ)*(d a b-c) ≤
      (n+1:ℝ)*∑ j, d (x j) (y j) := by
  exact Shifts.line hd e a b x y c links arms

example (X : ι → Plane) {γ η lam : ℚ} (e : 0 < η) (p : 0 < lam)
    (gap : (γ:ℝ) < Flow.length X) :
    ∃ (k : ℕ) (T : Type) (_ : Fintype T) (R : Chart ι T k) (f : T → Plane)
      (z : Slots ι k → Plane), R.γ = γ ∧ Placed X lam R f z ∧
      ∀ u, (R.upper u:ℝ) ≤ dist (X u.1) (X u.2) + η := by
  obtain ⟨k,T,inst,R,f,z,eq,actual,wire,up,hp,opp,room⟩ := realize_diameter X p e gap
  exact ⟨k,T,inst,R,f,z,eq,⟨actual,wire,hp,opp,room⟩,up⟩

example (e : Bool × Bool) : Fintype.card (Face e 2) = 27 := by
  simp [Fintype.card_prod]

example : Fintype.card (Cell Bool 2) = 81 := by
  simp [Cell,Slots,Shifts.Index,Fintype.card_prod]

variable [NumberField K] [TensorHeight.Rows K] [Fintype I]
  (t : Ticket K ι I n) (A : Arms ι I)

example {S : Type} (f : Base ι I → S) (g : S → J) (V : Menu K S) (ρ : ℚ)
    (h : Supply t.fixed A f V ρ) :
    Supply t.fixed A (g ∘ f) (Menu.map g V) ρ := h.relocate g

example {q : ℚ} (ok : t.table.L + (∑ e, A.bill t.table e) < (Fintype.card (ι×ι):ℚ)*q)
    {h : ℕ} (hh : 0 < h) (z : ℝ) :
    let m := lastIndex t A q z
    totalCost t A h m + (t.r:ℝ)*(2+(h*lanes ι m:ℕ)*z) ≤
      slots ι m*(h*lanes ι m:ℕ)*q := enough ok hh z

end DistantAudit
open Lean FiniteStock.Shifts FiniteStock.Shifts.Second
-- Inspect type and value edges. An inductive type by itself does not use
-- any of its constructors as a proof of a theorem.
set_option maxHeartbeats 180000000 in
run_cmd do
  let env ← getEnv
  let ns := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
  let noSyntax := [ns ++ `Menu, ns ++ `Cert, ns ++ `Derives, ns ++ `CertifiedSpan,
    ns ++ `Ready, ns ++ `BlockTests, ns ++ `aggregate,
    `ShortFit.Sheet, `InsertRows, `Real, `EuclideanSpace]
  let avoid := [ns ++ `Derives.check,ns ++ `Derives.grid,`RiemannHypothesis,`sorryAx,
    `Certified.Query.requests]
  let old := [`FiniteStock.WireGrid.grid_ZRes, `FiniteStock.WireGrid.sides_ZRes,
    `FiniteStock.WireGrid.repeat_tags, `FiniteStock.WireGrid.table,
    `WireUpper.one_grid,`WireUpper.Sufficient,`WireUpper.FineRead,
    `WireUpper.scaled_geometric,`WireUpper.basic_shift,`WireUpper.power_grid,
    `WireUpper.excludes,`WireUpper.pathFee,`FiniteStock.Offset.menu,
    `FiniteStock.Flow.ends,`FiniteStock.Flow.pulled,`FiniteStock.Flow.result]
  let roots := [
    (``Supply, [``Inputs.a,``FiniteStock.Shifts.Second.amount,``factor,``Arms.rho,``Nat.ceil,``Raw.edge,``Obj.map], noSyntax),
    (``Cable.packs, [``Supply,``amount_pos,``Nat.ceil,``FiniteStock.Direct.Packs], []),
    (``realize_diameter, [``Chart.mk,``quote_bounds,``arms,``pair_bound,``roundIndex_spec,``span_bounds], []),
    (``power_table, [``Supply,``Limits,``WireUpper.exact_powers,
      ``WireUpper.cleared_eq,``WireUpper.multiplier], []),
    (``Cable.read, [``Cable.active,``Cable.idle,``FiniteStock.Direct.Affordable.input], []),
    (``Cable.cost,[``Cable.one_cost, ``Cable.plugs_cost, ``Cable.site_sum, ``Cable.connector,
      ``Arms.bill,``Arms.joint,``arms_add,``FiniteStock.Direct.ColumnCosts.mul],
      [`FiniteStock.Offset.step_mean, `FiniteStock.Shifts.Second.mean, `FiniteStock.buy]),
    (``Chart.one_shift,[``common,``Shifts.line,``last_sum,``Chart.touch,``Chart.segment,
      ``Chart.endpoints,``Chart.total,``Chart.swap,``Chart.stretch],[]),
    (``common,[``Shifts.line,``last_sum,``IsPseudo.triangle],
      [`OAI.NumberTheory.Transcendence.Tensor.Layout.ZRes, ns ++ `Obj.ZRes,
        ns ++ `Obj.Res, ns ++ `Cert, `InsertRows.Rows]),
    (``Chart.refuse,[``Chart.one_shift,``Chart.inputs,``Flow.Test.passes,``Chart.dyadic,
      ``rotateColumns,``CubeMean.binary,``CubeMean.halve,``CubeMean.bisect,``CubeMean.finish,
      ``CubeMean.Shifts.cost,``CubeMean.Shifts.dist,``mean_pair,``Chart.same,``rotate],
      [`FiniteStock.CubeMean.insert,`FiniteStock.CubeMean.insertShifts,`FiniteStock.CubeMean.Means,
       `FiniteStock.CubeMean.vanish,`FiniteStock.CubeMean.rounds]),
    (``Ticket.direct_funded,[``Chart.menu,``Chart.spokes,``Chart.rejection,``FiniteStock.Direct.letter,
      ``FiniteStock.Direct.word,``FiniteStock.Direct.sale_tap,``FiniteStock.Direct.of_reserve,``FiniteStock.Direct.of_bit], []),
    (``Cable.stitch_map,[``Cable.stitch,``Cable.restrict_net,``Cable.weave,``Cable.shuffle,
      ``Cable.linked,``Cable.column_swap,``Cable.route_step,``connect,``chain,``card_face,``prod_cells,``plugs], []),
    (``FiniteStock.Direct.applyOrder, [``FiniteStock.Direct.funded_print,``FiniteStock.Direct.admitted,
      ``FiniteStock.Direct.Funded.finish,``FiniteStock.Direct.redeem,``FiniteStock.Direct.purchase,
      ``FiniteStock.Direct.root_order,``FiniteStock.Direct.root,``FiniteStock.Direct.prod_pack,
      ``ShortFit.Direct.first_table, ``ShortFit.Direct.finish],
      [`WireStock.normalize, `FiniteStock.buy, `FiniteStock.Shifts.Second.Extend]),
    (``excludes,[``WireUpper.billed,``WireUpper.basic_sheet,``WireUpper.basic_edge,
      ``WireGrid.net_price,``ShortFit.Sheet.tx], [])]
  for (root,need,banned) in roots do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut q := #[root]
    while !q.isEmpty do
      let n := q.back!
      q := q.pop
      if seen.contains n then continue
      seen := seen.insert n
      for name in avoid ++ old ++ banned do
        if name.isPrefixOf n then throwError "{root} reaches {n}"
      let some c := env.find? n | throwError "unavailable {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial {n}"
      let mut deps := c.type.getUsedConstantsAsSet
      match c with
      | .axiomInfo _ =>
        unless [`propext,`Classical.choice,`Quot.sound].contains n do
          throwError "other axiom {n}"
        axioms := axioms.insert n
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let some b := c.value? (allowOpaque := true) | throwError "missing body {n}"
        deps := deps.union b.getUsedConstantsAsSet
      | _ => _root_.Pure.pure ()
      for m in deps.toList do
        unless seen.contains m do q := q.push m
    for n in need do
      unless seen.contains n do throwError "{root} lacks {n}"
    logInfo m!"{root} reached {seen.size} type/body declarations, required {need.length}, axioms {axioms.toList}"

#print axioms FiniteStock.Shifts.Second.Cable.read
#print axioms FiniteStock.Shifts.Chart.one_shift
#print axioms FiniteStock.Shifts.Chart.refuse
#print axioms FiniteStock.Shifts.Second.Cable.stitch_map
#print axioms FiniteStock.Shifts.Second.Cable.cost
#print axioms FiniteStock.Direct.applyOrder
