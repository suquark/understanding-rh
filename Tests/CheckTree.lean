import Supplement.Sector.Readings
import RH.RampMainSingle
import RH.Prices.Supply.Registered
import Lean.Util.FoldConsts
import Lean.Util.FindExpr
import Lean.Util.CollectAxioms

/- Run as a non-module file to see the imported proof bodies. This only
   inspects the compiled environment. It creates no mathematical proof. -/
-- Pin the actual tolerances, ordering and output of the finite rule.
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open FiniteStock WireGrid
open scoped Classical
variable {ι K I : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
    {V : Menu K I} (x : Flow.Frame K ι I V)

open FiniteStock.Shifts FiniteStock.Shifts.Second
example : 0 < x.ticket.τ ∧ 0 < x.ticket.r ∧ 0 < x.ticket.b ∧ 0 < x.q :=
  ⟨x.ticket.slack,x.ticket.positive,x.ticket.scale,x.price⟩
example (q) (hq : q ∈ x.ticket.Q) :
    x.ticket.r*(Reserve.cost q.1:ℚ) ≤ x.ticket.b*(x.ticket.τ/2) := x.ticket.enough q hq
example (i j) : x.ticket.r < x.ticket.table.wire i j := x.links i j
example : (x.n+1:ℚ)*x.ticket.table.γ + (∑ e, x.ticket.table.arms e) ≤
    x.ticket.table.L := x.ticket.table.room
example : x.ticket.table.L + (∑ e, x.A.bill x.ticket.table e) <
    (Fintype.card (ι × ι):ℚ)*x.q := x.room
example : ∃ b : ℕ, x.n + 1 = 2^b := x.ticket.table.dyadic
example : x.b.Reject x.ticket.T x.ticket.u (x.ticket.table.tests (x.ticket.Q.image
    fun y => (Obj.map x.ticket.a y.1,(x.ticket.b:ℚ)*(y.2+x.ticket.τ))))
    (Finset.univ : Finset (ι × ι)).toList 0 x.ticket.table.γ := x.ticket.refuse
example : x.ticket.table.Refuses x.b x.ticket.list :=
  (x.ticket.table.rejection x.b _ _ _).mpr x.ticket.refuse
example : Supply x.ticket.fixed x.A x.k V (x.d*x.q) := x.powers
example : x.out = Menu.single (net K (Far.ends (Finset.univ : Finset (ι × ι)).toList
    (fun e => x.k (.inr e)))) (net_ne K _) ^ x.d := rfl

-- This is the only premise carrying a previously interpreted proof.
example [Nonempty ι] (child : Cert (Flow.lhs x.b.list) (Flow.rhs x.b.list)) :
    Menu.R x.out V := x.valid child
end

open Lean
namespace WireTreeReview

private def p := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
private def ht := `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
private def cube := `OAI.NumberTheory.Transcendence.Schanuel.Cube
private def sh := `FiniteStock.Shifts
private def sec := sh ++ `Second
private def ticket := sh ++ `Ticket
private def chart := sh ++ `Chart
private def plan :=
  `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows.Plan
private def deriv := p ++ `Derives
private def sale := `WireTicket.Sale
private def wo := `FiniteStock.WireOrder
private def dc := `FiniteStock.Direct
private def cb := sec ++ `Cable
private def wg := `FiniteStock.WireGrid
private def flow := `FiniteStock.Flow
private def frame := flow ++ `Frame
private def far := `FiniteStock.Far

private def lookup (env : Environment) (n : Name) : CoreM ConstantInfo := do
  let some c := env.find? n | throwError "Missing declaration {n}"
  return c

private def value (env : Environment) (n : Name) : CoreM Expr := do
  let some v := (← lookup env n).value? (allowOpaque := true)
    | throwError "Missing body {n}. Use the non-module audit, with private bodies."
  return v

private def includes (root : Name) (part : String) (e : Expr) (need : Array Name) : CoreM Unit := do
  let haveNames := e.getUsedConstantsAsSet
  for n in need do
    unless haveNames.contains n do throwError "{root} lacks {n} in its {part}"

private def signature (env : Environment) (root : Name) (need : Array Name) : CoreM Unit := do
  includes root "type" (← lookup env root).type need

private def body (env : Environment) (root : Name) (need : Array Name) : CoreM Unit := do
  includes root "body" (← value env root) need

private def checkAxioms (n : Name) : CoreM Unit := do
  let ax ← Lean.collectAxioms n
  for a in ax do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a} at {n}"

-- Stop only at upstream packages. Inspect local modules outside RH.* too.
private def externalModule (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i.toNat]!
  return #[`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ImportGraph,
    `ProofWidgets, `Plausible, `LeanSearchClient, `Lake, `Cli].any (·.isPrefixOf m)

-- On the negative side, include types AND values. getUsedConstantsAsSet
-- follows an inductive to every constructor, hence Frame to Frame.mk too.
private def exclude (env : Environment) (tag : String) (roots bad : Array Name)
    (badBodies : Array Name := #[]) : CoreM Unit := do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for n in roots do
    let _ ← lookup env n
    checkAxioms n
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `sorryAx || bad.any (·.isPrefixOf n) || n.toString.endsWith ".of_sound" then
      throwError "{tag} reaches forbidden declaration {n}"
    if externalModule env n then continue
    let c ← lookup env n
    if c.isUnsafe || c.isPartial then throwError "Non-total dependency {n} at {tag}"
    if !badBodies.isEmpty then
      if let some v := c.value? (allowOpaque := true) then
        let refs := v.getUsedConstantsAsSet
        for dep in badBodies do
          if refs.contains dep then throwError "{tag} uses {dep} in the body of {n}"
    count := count + 1
    for dep in c.getUsedConstantsAsSet.toList do
      unless seen.contains dep do pending := pending.push dep
  logInfo m!"{tag} checked {roots.size} roots and {count} local declarations"

-- Positive paths follow only constants in bodies, never constants merely
-- mentioned in a statement, and never edges from an inductive to its rules.
private def uses (env : Environment) (root : Name) (need : Array Name) : CoreM Unit := do
  let _ ← value env root
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut missing := need
  while !pending.isEmpty && !missing.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if externalModule env n then continue
    let c ← lookup env n
    if let some v := c.value? (allowOpaque := true) then
      for dep in v.getUsedConstants do
        missing := missing.filter (· != dep)
        unless seen.contains dep do pending := pending.push dep
  unless missing.isEmpty do throwError "No body path from {root} to {missing}"
  logInfo m!"{root} reaches all {need.size} required body dependencies"

private def domains : Expr → List Expr
  | .forallE _ a b _ => a :: domains b
  | _ => []

-- (constructor suffix, number of fields after parameters, recursive premises)
private def shape (env : Environment) (ind : Name) (rules : Array (Name × Nat × Nat)) :
    CoreM (Array Name) := do
  let some (.inductInfo info) := env.find? ind | throwError "Not inductive {ind}"
  let names := rules.map fun r => ind ++ r.1
  unless info.ctors.toArray == names && info.all == [ind] && info.numNested == 0 do
    throwError "Different inductive declaration {ind}, constructors {info.ctors}"
  for (suffix, arity, children) in rules do
    let n := ind ++ suffix
    let some (.ctorInfo c) := env.find? n | throwError "Not a constructor {n}"
    unless c.induct == ind && c.numFields == arity do
      throwError "{n} has {c.numFields} fields, expected {arity}"
    let mut k : Nat := 0
    for d in domains c.type do
      if d.getUsedConstantsAsSet.contains ind then
        unless d.getAppFn.isConstOf ind do throwError "Indirect recursive premise at {n}"
        k := k + 1
    unless k == children do throwError "{n} has {k} subtrees, expected {children}"
    logInfo m!"{n} has {arity} fields and {children} subtrees"
  return names

private def ban := #[`Cert, `Cert.sound, `CertifiedOrder, `CertifiedSpan, `Ready,
    `BlockTests, `aggregate, `Menu.R,
    `Menu.Allowed, `Menu.Trade, `tx_sum, `Derives.check].map (p ++ ·) ++
  #[flow ++ `Funded, flow ++ `of_sale, flow ++ `of_bit, flow ++ `of_reserve,
    `FiniteStock.Bill, `FiniteStock.split_rows, `WireUpper.Sufficient.priced,
    frame ++ `valid, flow ++ `issue, flow ++ `result, flow ++ `single,
    flow ++ `single_cap, wo ++ `apply, `WireUpper.one_grid, `WireCharge.Single,
    `InsertRows.Rows, `WireStock.programs, `WireStock.normalize, `WireStock.lower,
    far ++ `Seen, far ++ `Caps, far ++ `Supply.priced, far ++ `select, far ++ `excludes,
    far ++ `average, far ++ `lower, far ++ `Lower, far ++ `menu, far ++ `funded,
    far ++ `purchase, far ++ `uniform, far ++ `power_table, wo ++ `Tests,
    `Certified.Query, `Certified.LowerTest, sh ++ `offer, sh ++ `prepare, sh ++ `select,
    sh ++ `Placed, sh ++ `enlarge, sh ++ `realize_diameter, sh ++ `shifted_bound,
    chart ++ `menu, chart ++ `one_shift, ticket ++ `Read, ticket ++ `funded,
    sec ++ `Limits, sec ++ `Supply.priced, sec ++ `produce, sec ++ `power_table,
    sec ++ `excludes, sec ++ `stitch, sec ++ `plugs, sec ++ `mean, sec ++ `Extend,
    sec ++ `cost, sec ++ `Reads, sec ++ `uniform, sec ++ `purchase, dc, cb, ticket ++ `direct_funded]

private def front (env : Environment) : CoreM Unit := do
  let ds ← shape env deriv #[ (`grid,10,1), (`localMap,4,0), (`plus,12,0),
    (`comp,6,2), (`extend,5,1), (`join,6,2), (`reduceAt,9,1), (`place,8,1) ]
  let cs ← shape env sale #[ (`table,15,0) ]
  let _ ← shape env frame #[ (`mk,13,0) ]
  let _ ← shape env chart #[ (`mk,15,0) ]
  let _ ← shape env ticket #[ (`mk,19,0) ]
  let _ ← shape env (sec ++ `Arms) #[ (`mk,4,0) ]
  exclude env "outer rules" (ds ++ #[deriv, deriv ++ `relabel]) ban
  let strict := ban.push deriv
  exclude env "grid input" #[frame, frame ++ `mk, frame ++ `out, frame ++ `ticket,
    flow ++ `Test, flow ++ `Test.Reject, flow ++ `Test.Pass, flow ++ `lhs, flow ++ `rhs,
    frame ++ `b, frame ++ `powers, frame ++ `room, frame ++ `links, far ++ `ends,
    ticket, ticket ++ `mk, ticket ++ `list, ticket ++ `sale, ticket ++ `refuse,
    ticket ++ `enough, chart, chart ++ `mk, chart ++ `dyadic, chart ++ `Refuses, chart ++ `tests, chart ++ `rejection, chart ++ `ends, chart ++ `cell,
    chart ++ `tensor, chart ++ `Letter, chart ++ `cost, sh ++ `bundle, sh ++ `cycle,
    sec ++ `Arms,sec ++ `Inputs, ticket ++ `fixed, sec ++ `Arms.bill, sec ++ `Supply, sec ++ `amount, sec ++ `factor,
    wg ++ `net] (strict ++ #[far ++ `Table, far ++ `Supply, wg ++ `boundary, cube ++ `BP])
  exclude env "sale data" (cs ++ #[sale,`WireTicket.quotes,`WireTicket.entry,`WireTicket.realFees]) strict
  exclude env "sale preparation" #[sale ++ `map,sale ++ `mono,`WireTicket.shifted] strict
  signature env (deriv ++ `grid) #[frame, flow ++ `lhs, flow ++ `rhs, flow ++ `Test.list,
    deriv, frame ++ `out]
  signature env (deriv ++ `localMap) #[p ++ `Dominated]
  signature env (deriv ++ `plus) #[`Bool, p ++ `Raw.of, p ++ `Raw.label, p ++ `Menu.single]
  signature env (deriv ++ `reduceAt) #[`Receipts.Receipt, `Receipts.Receipt.Z, p ++ `Menu.map]
  signature env (deriv ++ `place) #[`Finset, `Eq, p ++ `Menu.map]
  body env (deriv ++ `relabel) #[deriv ++ `place, p ++ `Obj.map_congr]
  signature env (frame ++ `mk) #[ticket, sec ++ `Arms, sec ++ `Supply, sec ++ `Arms.bill, `Rat]
  signature env (chart ++ `mk) #[`Rat,sh ++ `cycle,sh ++ `Slots]
  signature env (ticket ++ `mk) #[sale, flow ++ `Test, chart, chart ++ `tests,
    flow ++ `Test.Reject, ht ++ `Reserve.cost, `Rat, `Finset]
  signature env (ticket ++ `sale) #[sale, ticket ++ `Q, ticket ++ `r, ticket ++ `u]
  for column in #[`r,`u,`τ] do signature env (ticket ++ column) #[`Rat]
  for column in #[`L,`γ,`upper,`wire,`arms] do signature env (chart ++ column) #[`Rat]
  body env (chart ++ `Refuses) #[flow ++ `Test.Pass,flow ++ `wire,p ++ `Menu.single, chart ++ `upper, chart ++ `γ]
  signature env (chart ++ `meet) #[sh ++ `cycle,chart ++ `site]
  signature env (chart ++ `total) #[chart ++ `wire,chart ++ `arms]
  signature env (chart ++ `stretch) #[chart ++ `wire,chart ++ `upper]
  signature env (chart ++ `room) #[chart ++ `L,chart ++ `γ,chart ++ `arms]
  body env (flow ++ `Test.Reject) #[flow ++ `Test.Pass, flow ++ `wire, p ++ `Menu.single]
  body env (flow ++ `Test.list) #[`Finset.attach, `Finset.sup']
  body env (flow ++ `lhs) #[`List.prod, `Max.max]
  body env (flow ++ `rhs) #[`List.prod]
  signature env (frame ++ `powers) #[sec ++ `Supply,ticket ++ `fixed,frame ++ `d,frame ++ `q,frame ++ `k]
  signature env (ticket ++ `refuse) #[flow ++ `Test.Reject,chart ++ `tests,ticket ++ `table,ticket ++ `test,ticket ++ `T,ticket ++ `u]
  signature env (frame ++ `room) #[sec ++ `Arms.bill, chart ++ `L,frame ++ `q]
  body env (frame ++ `out) #[p ++ `Menu.single, wg ++ `net, far ++ `ends, `Finset.toList]
  body env (wg ++ `net) #[p ++ `Raw.edge]
  body env (sec ++ `Supply) #[`Nat.ceil,sec ++ `factor,sec ++ `amount]
  body env (sec ++ `factor) #[p ++ `Raw.edge,p ++ `Obj.map,chart ++ `cell,sec ++ `Inputs.a]
  body env (sec ++ `amount) #[sec ++ `Inputs.τ,sec ++ `Inputs.b,sec ++ `Arms.rho,chart ++ `wire,sec ++ `Inputs.r]
  body env (sec ++ `Arms.bill) #[sec ++ `Arms.cap,sec ++ `Arms.rho,chart ++ `left,chart ++ `right]
  body env (far ++ `ends) #[`List.map]
  signature env (sale ++ `table) #[ht ++ `IntegralEntries, ht ++ `GradedSum,
    ht ++ `GradedSum.value, ht ++ `GradedSum.Fits, ht ++ `tax,
    `WireTicket.quotes, `WireTicket.shifted, p ++ `Raw.of, p ++ `Obj.map]
  body env (sale ++ `map) #[sale ++ `table, p ++ `Obj.map_map]
  uses env `WireTicket.quotes #[`WireTicket.entry,p ++ `Raw.label]
  body env (sale ++ `mono) #[sale ++ `table]

-- Look at each minor premise of the actual recursor application. A use in
-- another branch cannot satisfy a missing obligation in this branch.
private def minors (env : Environment) (root ind : Name)
    (required : Array (Array Name)) : CoreM (Array Expr) := do
  let recName := ind ++ `rec
  let recOnName := ind ++ `recOn
  let some (.recInfo r) := env.find? recName | throwError "Missing recursor {recName}"
  unless r.numMinors == required.size do throwError "Different minor count for {recName}"
  let v ← value env root
  let some call := v.find? (fun e => (e.isAppOf recName || e.isAppOf recOnName) &&
      e.getAppNumArgs >= r.getMajorIdx + 1)
    | throwError "No saturated induction on {ind} in {root}"
  let first := if call.isAppOf recName then r.getFirstMinorIdx
               else r.numParams + r.numMotives + r.numIndices + 1
  let casesFound := call.getAppArgs.extract first (first + required.size)
  unless casesFound.size == required.size do throwError "Missing cases in {root}"
  for i in [:required.size] do
    includes root s!"minor {i}" casesFound[i]! required[i]!
    logInfo m!"{root} branch {i} uses {required[i]!}"
  return casesFound

private def interpretation (env : Environment) : CoreM Unit := do
  let check := deriv ++ `check
  let cert := p ++ `Cert
  let valid := frame ++ `valid
  signature env check #[deriv, cert]
  signature env (cert ++ `mk) #[deriv, p ++ `Menu.R]
  body env (p ++ `Menu.R) #[p ++ `CertifiedOrder]
  let arms ← minors env check deriv #[
    #[deriv ++ `grid, valid], #[cert ++ `localMap], #[cert ++ `plus], #[cert ++ `comp],
    #[cert ++ `laws], #[cert ++ `laws], #[cert ++ `reduce],
    #[deriv ++ `place, p ++ `Menu.relocate]]
  unless (arms[0]!.find? (fun e => e.isApp && e.isAppOf valid && e.appArg!.consumeMData == mkBVar 0)).isSome do
    throwError "Frame.valid did not read the grid child's certificate"
  body env (cert ++ `localMap) #[deriv ++ `localMap, p ++ `Dominated.tx]
  body env (cert ++ `plus) #[deriv ++ `plus, p ++ `tx_sum]
  body env (cert ++ `comp) #[deriv ++ `comp, p ++ `Menu.compatible]
  body env (cert ++ `laws) #[deriv ++ `extend, deriv ++ `join, p ++ `Menu.compatible]
  body env (cert ++ `reduce) #[deriv ++ `reduceAt, `Receipts.Receipt.retract]
  body env (p ++ `Menu.relocate) #[p ++ `CertifiedOrder.map]
  body env (p ++ `tx_sum) #[p ++ `sum_at, p ++ `CertifiedSpan.of_blocks, p ++ `BlockTests.of_single]
  body env (p ++ `CertifiedSpan) #[p ++ `Ready, p ++ `Words, p ++ `DualBound]
  body env (p ++ `Ready) #[p ++ `images]
  body env (p ++ `images) #[p ++ `Mask]
  body env (p ++ `Ready.merge) #[p ++ `Mask.tensor, p ++ `word_induction]
  body env (p ++ `Ready.packets) #[p ++ `Mask.res]
  body env (p ++ `aggregate) #[p ++ `word_insert, p ++ `words_light, p ++ `DualBound.mul]
  body env (p ++ `CertifiedSpan.of_blocks) #[p ++ `Ready.units, p ++ `UnitRows.powers]
  body env (p ++ `CertifiedSpan.substitute) #[p ++ `aggregate, p ++ `DualBound.trans]
  body env (p ++ `BlockTests.of_single) #[p ++ `BlockTests.combine, p ++ `AtOne.powers]
  body env (p ++ `BlockTests.combine) #[p ++ `aggregate, p ++ `DualBound.trans]
  body env `ShortFit.Direct.first_table #[p ++ `CertifiedSpan.cheap, p ++ `Ready.packets,
    ht ++ `finiteBill.redeem]
  body env `ShortFit.Direct.finish #[p ++ `BlockTests.combine]
  body env (p ++ `CertifiedSpan.payment) #[p ++ `Ready.recode, p ++ `CertifiedSpan.cheap]
  body env (p ++ `Ready.recode) #[p ++ `common_bits, p ++ `AtOne.mul]
  body env (p ++ `common_bits) #[p ++ `Single.of_columns, p ++ `shared_slices, p ++ `Mask.reindex]
  body env (cert ++ `relabel) #[deriv ++ `relabel, p ++ `Menu.relocate]
  signature env valid #[frame, cert, frame ++ `out, p ++ `Menu.R]
  body env valid #[ticket ++ `direct_funded, cb ++ `capacity, cb ++ `read, cb ++ `stitch_map,
    cb ++ `cost, cb ++ `packs, sec ++ `Supply.relocate, dc ++ `applyOrder]
  body env (ticket ++ `direct_funded) #[chart ++ `rejection,chart ++ `menu, dc ++ `letter, dc ++ `word]
  body env (chart ++ `menu) #[wg ++ `wire_menu,chart ++ `spokes,chart ++ `refuse]
  body env (chart ++ `refuse) #[sh ++ `rotateColumns,chart ++ `dyadic,chart ++ `one_shift,chart ++ `passes,
    chart ++ `inputs, chart ++ `roads]
  body env (chart ++ `one_shift) #[sh ++ `common,wg ++ `net_price,chart ++ `touch,
    chart ++ `endpoints,chart ++ `segment]
  body env (sh ++ `common) #[sh ++ `line]
  body env (sh ++ `line) #[sh ++ `last_sum,
    `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.triangle]
  uses env (chart ++ `one_shift) #[sh ++ `bound_step, chart ++ `charge, chart ++ `meet,
    chart ++ `stretch, chart ++ `total, chart ++ `room, sh ++ `mean_pair,
    `FiniteStock.CubeMean.Shifts.cost, `FiniteStock.CubeMean.Shifts.dist, sh ++ `rotate]
  uses env (sh ++ `realize_diameter) #[sh ++ `roundIndex_spec, sh ++ `span_bounds]
  uses env (chart ++ `refuse) #[sh ++ `directions, sh ++ `period, `FiniteStock.CubeMean.binary,
    `FiniteStock.CubeMean.insertDirections, `FiniteStock.CubeMean.bisect, `FiniteStock.CubeMean.halve,
    `FiniteStock.CubeMean.half_step, `FiniteStock.CubeMean.finish]
  exclude env "first grid" #[chart ++ `refuse] #[`FiniteStock.CubeMean.insert,
    `FiniteStock.CubeMean.insertShifts, `FiniteStock.CubeMean.Means, `FiniteStock.CubeMean.uniform_at,
    `FiniteStock.CubeMean.vanish, `FiniteStock.CubeMean.collect, `FiniteStock.CubeMean.rounds]
  body env (flow ++ `Test.passes) #[flow ++ `unpack, flow ++ `cert_pay]
  body env (flow ++ `cert_pay) #[`FiniteStock.pay_ne_max, cert ++ `comp]
  body env (flow ++ `unpack) #[`FiniteStock.pay_mul]
  body env (dc ++ `letter) #[dc ++ `sale_tap,dc ++ `of_reserve,dc ++ `of_bit,
    dc ++ `reserve_room, dc ++ `active_columns, dc ++ `place_columns]
  body env (cb ++ `read) #[cb ++ `active,cb ++ `idle,dc ++ `Affordable.input]
  body env (cb ++ `packs) #[sec ++ `amount_pos, `Nat.ceil]
  body env (cb ++ `capacity) #[sec ++ `enough,sec ++ `card_slot]
  body env (cb ++ `cost) #[cb ++ `one_cost, cb ++ `choices]
  body env (cb ++ `one_cost) #[cb ++ `plugs_cost,cb ++ `choices,sec ++ `card_cells,
    dc ++ `Funded.mul,dc ++ `Funded.pow]
  body env (cb ++ `plugs_cost) #[sec ++ `card_face,cb ++ `fixed_prod,cb ++ `bit_cost,sec ++ `arms_add]
  body env (cb ++ `bit_cost) #[dc ++ `of_bit, cb ++ `connector]
  signature env (cb ++ `connector) #[dc ++ `ColumnCosts]
  body env (cb ++ `connector) #[dc ++ `Affordable.input, cb ++ `site_sum]
  body env (cb ++ `stitch_map) #[cb ++ `stitch,cb ++ `linked]
  body env (cb ++ `linked) #[cb ++ `joint,cb ++ `route_step]
  body env (cb ++ `joint) #[cb ++ `column_swap]
  body env (cb ++ `stitch) #[cb ++ `restrict_net,p ++ `Menu.relocate,sec ++ `parallel]
  body env (cb ++ `restrict_net) #[cb ++ `weave, sec ++ `card_face]
  body env (cb ++ `weave) #[cb ++ `shuffle,sec ++ `connect]
  uses env (cb ++ `stitch_map) #[sec ++ `chain,sec ++ `prod_cells,cb ++ `advance]
  uses env (cb ++ `cost) #[sec ++ `Arms.bill,sec ++ `Arms.joint, cb ++ `site_sum]
  body env (dc ++ `Funded.finish) #[dc ++ `offset_bill, dc ++ `Bill.join]
  signature env (dc ++ `sale_tap) #[sale,dc ++ `Affordable, ht ++ `Spool.Program]
  body env (dc ++ `sale_tap) #[dc ++ `coefficient, ht ++ `Basis.graded, dc ++ `pure_const]
  body env (dc ++ `coefficient) #[dc ++ `cons_label,dc ++ `TermFee.join,ht ++ `GradedSum.step]
  body env (dc ++ `TermFee.join) #[dc ++ `Affordable.through,p ++ `tx_sum,p ++ `CertifiedOrder.mul_right]
  uses env (ht ++ `Basis.expand) #[ht ++ `GradedSum.norm, ht ++ `GradedSum.collect, ht ++ `term_count]
  body env (dc ++ `of_reserve) #[dc ++ `reserve]
  body env (dc ++ `of_bit) #[dc ++ `plain, ht ++ `LocalBound]
  body env (dc ++ `Funded) #[ht ++ `Spool.Program, dc ++ `Bill]
  body env (dc ++ `Funded.pow) #[ht ++ `Spool.Program.pow, dc ++ `Bill.copies]
  body env (dc ++ `Funded.mul) #[ht ++ `Spool.Program.mul, dc ++ `Bill.join]
  body env (dc ++ `Bill) #[dc ++ `ColumnCosts]
  body env (dc ++ `ColumnCosts) #[dc ++ `Affordable]
  body env (dc ++ `Bill.join) #[dc ++ `ColumnCosts.mul]
  body env (dc ++ `ColumnCosts.mul) #[dc ++ `Affordable.mul]
  signature env (dc ++ `active_columns) #[dc ++ `ColumnCosts]
  body env (dc ++ `active_columns) #[dc ++ `Affordable.one]
  body env (dc ++ `applyOrder) #[dc ++ `lower, dc ++ `Funded.finish, dc ++ `funded_print,
    dc ++ `redeem,`ShortFit.Direct.first_table,`ShortFit.Direct.finish]
  signature env (dc ++ `lower) #[p ++ `Menu.R, p ++ `CertifiedSpan]
  body env (dc ++ `funded_print) #[dc ++ `reserve,dc ++ `repetitions, dc ++ `admitted]
  body env (dc ++ `admitted) #[dc ++ `combine,p ++ `Obj.leftInverse_map]
  body env (dc ++ `redeem) #[dc ++ `purchase,dc ++ `select_column,p ++ `CertifiedOrder.buy]
  body env (dc ++ `select_column) #[`Finset.exists_le_of_sum_le,p ++ `Obj.leftInverse_map]
  body env (dc ++ `purchase) #[dc ++ `root_order,dc ++ `prod_pack,dc ++ `extend]
  body env (dc ++ `root_order) #[dc ++ `root]
  body env (dc ++ `root) #[p ++ `Ready.extend, p ++ `words_pad, p ++ `CertifiedSpan.cheap,
    p ++ `CertifiedSpan.of_blocks]
  exclude env "direct supply and packing" #[dc ++ `applyOrder,dc ++ `sale_tap,
    cb ++ `cost,cb ++ `stitch_map] #[`FiniteStock.buy,`FiniteStock.of_stage,`FiniteStock.Bill,
    wo, `WireStock.normalize,sec ++ `mean, sec ++ `Extend, sec ++ `purchase,
    `FiniteStock.CubeMean.insert,`InsertRows.Rows,`ShortFit.Sheet]
  uses env check #[valid,dc ++ `sale_tap,dc ++ `coefficient,chart ++ `refuse,chart ++ `one_shift,
    ticket ++ `direct_funded,sh ++ `last_sum,cb ++ `read,cb ++ `stitch,cb ++ `cost,
    sec ++ `enough,cb ++ `plugs_cost,cb ++ `capacity,
    dc ++ `purchase,dc ++ `admitted,dc ++ `redeem, p ++ `tx_sum,
    p ++ `sum_at, p ++ `BlockTests.of_single, p ++ `CertifiedSpan.of_blocks, p ++ `aggregate,
    p ++ `CertifiedSpan.substitute, `ShortFit.Direct.first_table, `ShortFit.Direct.finish,
    ht ++ `finiteBill.redeem, `Receipts.Receipt.retract]
  for n in #[check, valid, dc ++ `sale_tap, dc ++ `applyOrder, dc ++ `purchase, cb ++ `cost] do checkAxioms n

private def registration (env : Environment) : CoreM Unit := do
  -- Preparatory lemmas can use an older Cert. They cannot invoke this
  -- interpretation or its semantic grid rule before getting a subtree.
  let prior := #[sh ++ `prepare,sh ++ `offer,sh ++ `select,sh ++ `realize_diameter,
    sh ++ `enlarge,sh ++ `from_point,sh ++ `slack,sh ++ `choose_scale,flow ++ `recover,
    flow ++ `Test.pack,sec ++ `choose_quotes,sec ++ `produce,sec ++ `excludes,sec ++ `power_table,
    `Certified.Kit.LocalSheet.Coupling.blocked]
  exclude env "preparation before the rule" prior #[deriv ++ `check,
    flow ++ `grid_checked, frame ++ `valid, ticket ++ `direct_funded, chart ++ `menu, dc, cb] #[deriv ++ `grid]
  signature env (flow ++ `single) #[`WireCharge.Single]
  body env (flow ++ `single) #[flow ++ `single_cap]
  body env (flow ++ `single_cap) #[sh ++ `offer,sec ++ `produce,flow ++ `issue]
  body env (sh ++ `offer) #[sh ++ `enlarge,sh ++ `select,sh ++ `reindex,sh ++ `choose_scale,chart ++ `rejection,
    ticket ++ `mk,sale ++ `map]
  body env (sh ++ `inputScale) #[sh ++ `inputLength,ht ++ `Reserve.cost]
  body env (sec ++ `lastIndex) #[sec ++ `terminalIndex,sec ++ `gap]
  body env (sh ++ `prepare) #[`Certified.Kit.LocalSheet.Coupling.blocked,
    flow ++ `thresholds,flow ++ `recover]
  body env (sh ++ `select) #[sh ++ `prepare,sh ++ `realize_diameter]
  body env (flow ++ `issue) #[flow ++ `grid_checked,frame ++ `mk]
  uses env (sh ++ `offer) #[sh ++ `arms,sh ++ `wrap,sh ++ `adjacent,sh ++ `shrink,
    sh ++ `slack,sh ++ `from_point,sh ++ `reserve_map]
  uses env `Certified.Kit.LocalSheet.Coupling.blocked
    #[`FinitePrice.FiniteTest.exact_table, `Certified.Kit.LocalSheet.Replies.ofPages, flow ++ `Test.pack]
  body env `WireUpper.allowed #[`Certified.leaves]
  body env (sec ++ `produce) #[sec ++ `choose_quotes,sec ++ `power_table,sec ++ `excludes]
  body env (sec ++ `power_table) #[`WireUpper.exact_powers]
  body env (sec ++ `excludes) #[`WireUpper.billed,`WireUpper.allowed,`WireUpper.basic_sheet,
    `WireUpper.basic_edge,wg ++ `net_price]
  uses env (sec ++ `produce) #[sec ++ `connection_quotes, sec ++ `sum_bound,
    ticket ++ `fixed_read,ticket ++ `fixed_bits,sh ++ `shifted_bound]
  body env (flow ++ `grid_checked) #[deriv ++ `check, deriv ++ `grid, p ++ `Cert.tree]
  uses env (flow ++ `single) #[deriv ++ `check, frame ++ `valid, dc ++ `sale_tap,
    dc ++ `redeem,cb ++ `packs,chart ++ `menu,sh ++ `select,sec ++ `excludes,`Certified.leaves]
  checkAxioms (flow ++ `single)
  body env (p ++ `Book.Schedule.forbidden) #[p ++ `Square.test_of_words, p ++ `CertifiedSpan.payment,
    p ++ `Ready.merge, p ++ `DualBound.mono]

private def absent (env : Environment) : CoreM Unit := do
  let old := #[`Square.interval_of_miss, `Square.tile, `Square.backup, `PowerTable, `Runs.periodic,
    `MaskSum, `MaskSum.single, `MaskSum.test, `MaskSum.times,
    `LinearRows, `LinearRows.times, `Ready.column, `wordLimit,
    `word_union, `word_singleton, `Obj.entrySet, `Obj.capacity,
    `Obj.light_capacity, `Obj.Light.zero, `FiniteHeight.bill, `FiniteHeight.billRat,
    `FiniteHeight.bill_rat, `FiniteHeight.paid,
    `words_zero, `words_empty, `Packets.mono, `AtPrecision, `Runs, `Runs.direct, `Runs.change, `Runs.sound, `Runs.finite, `Splice,
    `Splice.plan, `partitionCopies, `splitCopies, `letterStart, `issueStart, `mask_words,
    `coin_bits, `fix_bits, `Square.test_blocks, `Bought.block, `CertifiedSpan.padded,
    `sum_run, `History, `Claim, `Cert.prior, `Cert.of_sound].map (p ++ ·) ++
    #[`wire, `arm, `pick_margin, `book, `compile, `charge, `exact_count, `Star.joined].map (plan ++ ·) ++
    #[`Certified.Minimum, `Certified.Signed, `Certified.Numeric.Trial.quote,
      `Certified.Numeric.Trial.solve, `Certified.Numeric.Trial.optimal, `Certified.Numeric.Trial.success,
      `Certified.Kit.LocalSheet.Path, `Certified.Kit.LocalSheet.feedback, `Certified.Kit.LocalSheet.Request.Run,
      `Certified.Minimum.history, `Certified.Kit.Station.checked, `Certified.Derivation.kit,
      `Certified.Minimum.allowed, `Certified.Query, `Certified.LowerTest]
  for n in #[`OAI.NumberTheory.Transcendence.Tensor.Layout.ZRes, p ++ `Obj.ZRes] do
    if env.contains n then throwError "Old integral restriction {n}"
  for n in #[`grid_ZRes, `segment, `chain, `loop_any, `join, `zprod, `sides_ZRes, `one_strip,
      `ends_coarse, `point_cell, `coarse, `repeat_tags, `strip_prod, `res_of_ZRes,
      `net_repeat, `length_repeat, `table] do
    if env.contains (wg ++ n) then throwError "Retired wire declaration {wg ++ n}"
  for n in #[`WireUpper.Sufficient, `WireUpper.one_grid, `WireUpper.power_grid, `WireUpper.pathFee,
      `WireUpper.basic_shift, `WireUpper.scaled_geometric, `WireUpper.excludes,
      `FiniteStock.Offset.menu, `FiniteStock.Offset.spokes,
      flow ++ `ends, flow ++ `join_ends, flow ++ `pulled, flow ++ `result,
      flow ++ `Seen, flow ++ `read, flow ++ `letter,
      `WireTicket.Code, `WireTicket.Proof, `WireTicket.Placement, `WireCharge.Paid,
      `FiniteStock.RowBill, `FiniteStock.quote_rows, `FiniteStock.rowReserve,
      `WireUpper.table, `WireUpper.sampled, `WireStock.move_cost, `WireStock.uniform,
      `FiniteStock.scaffold, `FiniteStock.tile_product, `WireUpper.Written] do
    if env.contains n then throwError "Retired declaration is present {n}"
  for n in #[far ++ `funded, far ++ `Table, far ++ `Supply, far ++ `select, far ++ `lower,
      far ++ `average, far ++ `purchase, frame ++ `refusal, frame ++ `large, frame ++ `balance,
      wg ++ `boundary,wg ++ `sides,`FiniteStock.Offset.first_read] do
    if env.contains n then throwError "Retired comparison {n}"
  for name in #[`RH.Prices.Motion.Map,
    `RH.Prices.Market.RowStage,
    `RH.Prices.WireGrid.Average.CubeContract,
    `RH.Prices.WireGrid.Average.CubeMean,
    `RH.Prices.WireGrid.Average.CubeMeans,
    `RH.Prices.WireGrid.Average.CubeSettle,
    `RH.Prices.WireGrid.Costs.WireShift,
    `RH.Prices.WireGrid.Costs.WireUniform,
    `RH.Prices.WireGrid.First.ShiftPaid,
    `RH.Prices.WireGrid.Order.BridgeFee,
    `RH.Prices.WireGrid.Order.BridgeOrder,
    `RH.Prices.WireGrid.Order.FlowLetters,
    `RH.Prices.WireGrid.Order.FlowProgram,
    `RH.Prices.WireGrid.Order.FlowSale,
    `RH.Prices.WireGrid.Pricing.WireRowSplit,
    `RH.Prices.WireGrid.Second.EndPrice,
    `RH.Prices.WireGrid.Second.ShiftAverage,
    `RH.Prices.WireGrid.Second.SlotMean,
    `RH.Prices.WireGrid.Average.CubeCharge,
    `RH.Prices.WireGrid.Average.WireAxes,
    `RH.Prices.WireGrid.Average.WireOffset,
    `RH.Prices.WireGrid.Average.WirePlacement,
    `RH.Prices.WireGrid.Average.WireShiftMean,
    `RH.Prices.WireGrid.Cells.WireMetric,
    `RH.Prices.WireGrid.Cells.WireOffsetEnds,
    `RH.Prices.WireGrid.Cells.WireStrips,
    `RH.Prices.WireGrid.Data.FarSupply,
    `RH.Prices.WireGrid.Far.FarAverage,
    `RH.Prices.WireGrid.Far.FarExclude,
    `RH.Prices.WireGrid.Far.FarLetter,
    `RH.Prices.WireGrid.Far.FarLower,
    `RH.Prices.WireGrid.Far.FarMenu,
    `RH.Prices.WireGrid.Far.FarPower,
    `RH.Prices.WireGrid.Far.FarPurchase,
    `RH.Prices.WireGrid.Far.FarRead,
    `RH.Prices.WireGrid.Far.FarSelect,
    `RH.Prices.WireGrid.Far.FarUniform,
    `RH.Prices.WireGrid.First.FlowRefusal,
    `RH.Prices.WireGrid.First.WireOffsetRefusal,
    `RH.Prices.WireGrid.Order.FlowResult,
    `RH.Prices.WireGrid.Words.WireOffsetMenu,

      `RH.Prices.WireGrid.Cells.WireActual, `RH.Prices.WireGrid.Cells.CubeFace,
      `RH.Prices.WireGrid.Cells.WireBoundary, `RH.Prices.WireGrid.Cells.WireChain,
      `RH.Prices.WireGrid.Cells.WireRepeats, `RH.Prices.WireGrid.Data.WireSufficient,
      `RH.Prices.WireGrid.Average.WireInput, `RH.Prices.WireGrid.Average.WireOffsetRound,
      `RH.Prices.WireGrid.Average.WireOneGrid, `RH.Prices.WireGrid.Average.WireRational,
      `RH.Prices.WireGrid.Average.WireRationalPower, `RH.Prices.WireGrid.Average.WireUpper,
      `RH.Prices.WireGrid.Geometry.WireScaled, `RH.Prices.WireGrid.Order.FlowEnds,
      `RH.Prices.WireGrid.Order.FlowPayment, `RH.Prices.WireGrid.Average.CubeBalance, `RH.Prices.WireGrid.Cells.CubeDevice,
      `RH.Prices.WireGrid.Average.CubeSingle, `RH.Prices.WireGrid.Cells.CubeCount,
      `RH.Prices.WireGrid.Average.WireSample, `RH.Prices.WireGrid.Average.CubeVirtual,
      `RH.Prices.WireGrid.Average.CubeDistance, `RH.Prices.WireGrid.Average.WireDisplace] do
    if env.header.moduleNames.contains name then throwError "Old grid import {name}"
  for n in old do
    if env.contains n then throwError "Retired declaration is present {n}"
  logInfo m!"{old.size} retired names absent in the imported environment"

-- This block runs when a complete root has been imported. It is deliberately
-- strict about both paths to the same proof of the arithmetic test.
private def endpoints (env : Environment) : CoreM Unit := do
  let rh := `OAI.NumberTheory.ExtendedRiemannHypothesis
  let depth := rh ++ `Envelope.FiniteRows.Depth
  uses env `UniformDigits.BinaryFanPaid.two #[`UniformDigits.BinaryFanPaid.add_missing_exact,
    `UniformDigits.BinaryInitial.Paid.copy_sum, `UniformDigits.BinaryChoice.omitted_two,
    `UniformDigits.BinaryChoice.omitted_sum, `UniformDigits.BinaryChoice.Omitted.joint]
  uses env `UniformDigits.Whole.Endpoint.compare_scaled #[rh ++ `Probes.Rows.completion,
    `ArcCost.cover_band]
  let square := `UniformDigits.BinarySquare
  uses env (square ++ `Scheme.difference) #[square ++ `Raw.Edge.compare,
    square ++ `Sources.inverse_low, square ++ `Scheme.paired,
    square ++ `Sources.left_above, square ++ `Sources.permuted_sq]
  let acc := `UniformDigits.BinaryAccount
  let powers := `UniformDigits.BinaryConvex
  uses env `UniformDigits.Whole.Endpoint.at_one #[acc ++ `account, acc ++ `strip_loss,
    acc ++ `cone_price, acc ++ `direction_area, acc ++ `missed_area,
    acc ++ `Horizontal.match_cost, acc ++ `shell_price, powers ++ `xProfile_zero,
    powers ++ `xProfile_bound, `ArcCost.Pairing.balance]
  uses env `UniformDigits.Whole.selected_reads #[powers ++ `paidDepth_le, powers ++ `xProfile_apply,
    square ++ `packetOfSplit, square ++ `Mask.pay, square ++ `Sources.baseline,
    square ++ `Profile.output_strict, square ++ `Scheme.difference]
  let axis := rh ++ `BoseMeasure
  let inputs := `Certified.RationalRead.LocalBound.FiniteDemand
  let sheet := inputs ++ `Visit.Sheet
  uses env `ArcCost.radial_bound #[`ArcCost.Response.compare, `ArcCost.Response.ramp,
    `ArcCost.arc_total, `ArcCost.fee_total, axis ++ `kernel_le, axis ++ `mul_cosh_le]
  uses env (sheet ++ `recover) #[sheet ++ `fixed_columns, sheet ++ `exact_factor,
    `ExactPrice.RationalOnly.same, rh ++ `Patch.projection_eq]
  uses env (inputs ++ `Probe.Column.pay) #[inputs ++ `Probe.Column.recover,
    inputs ++ `Probe.factor_bounds, `Certified.Watch.mesh_near]
  let units := `OAI.NumberTheory.Transcendence.Tensor.Tropical.Units
  uses env `ShortFit.Book.issue #[units ++ `keep, units ++ `build, units ++ `evaluate]
  uses env (depth ++ `upper_price) #[units ++ `build, units ++ `settle,
    depth ++ `realize, depth ++ `asPrice, depth ++ `restore, depth ++ `absent]
  let mark := `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
  body env (plan ++ `paper_wall) #[plan ++ `height, flow ++ `single]
  body env (plan ++ `height) #[`WireCharge.Single.exclude, `Certified.FiniteInput.by_bits,
    depth ++ `LeafCut.prices, depth ++ `LeafCut.fits, depth ++ `LeafCut.value_series]
  body env `WireCharge.Single.exclude #[sale ++ `table, `WireTicket.live,
    `Certified.FiniteInput.tax_iff, ht ++ `row_product_zero]
  uses env (depth ++ `cover) #[depth ++ `upper_price, depth ++ `LeafCut.series,
    depth ++ `LeafCut.bundle, ht ++ `GradedSum.collect, dc ++ `coefficient]
  exclude env "retired prime cuts" #[depth ++ `cover] #[depth ++ `LeafCut.offer,
    depth ++ `LeafCut.takeAt, plan ++ `depthOf, dc ++ `split_rows, `WireCharge.residual]
  body env (plan ++ `paper_wall) #[`Certified.Kit.LocalSheet.Coupling.paper_at]
  uses env `Certified.Kit.LocalSheet.Coupling.paper_at #[`Certified.Kit.LocalSheet.Coupling.Minimum.reject]
  body env (depth ++ `same) #[plan ++ `paper_wall]
  body env (depth ++ `payment) #[depth ++ `same]
  uses env (depth ++ `cover) #[depth ++ `payment, plan ++ `paper_wall, flow ++ `single]
  body env (rh ++ `stock) #[`Certified.Derivation.initial, depth ++ `cover]
  body env `Certified.Derivation.initial #[`Certified.Kit.seed_one, rh ++ `Price.Height.inputFailures]
  uses env `Certified.Kit.seed_one #[`InsertRows.seed_one, `Unfixed.four, p ++ `Book.Schedule.forbidden]
  uses env (rh ++ `Price.Height.inputFailures) #[mark ++ `failures, mark ++ `impossible_at_switch,
    p ++ `Square.failure_on, p ++ `Square.layer_of_test]
  uses env `RampSingleBand.checked_at #[p ++ `Book.Schedule.forbidden, p ++ `CertifiedSpan.payment,
    dc ++ `root, dc ++ `purchase, p ++ `Ready.recode, p ++ `common_bits, p ++ `Ready.merge,
    p ++ `CertifiedSpan.of_blocks, p ++ `CertifiedSpan.substitute, p ++ `aggregate,
    ht ++ `finiteBill.redeem, `ShortFit.Direct.first_table, `ShortFit.Direct.finish]
  body env `RampSingleBand.from_binary_tables #[`RampSingleBand.checked, `Disk.Binary.rh_of_integer]
  body env `RampSingleBand.checked #[`RampSingleBand.checked_at]
  uses env `RampSingleBand.checked_at #[rh ++ `stock, `Certified.Kit.seed_one, plan ++ `paper_wall,
    flow ++ `single, deriv ++ `check, frame ++ `valid, dc ++ `sale_tap, flow ++ `issue,
    sh ++ `inputLength,sec ++ `terminalIndex,ticket ++ `direct_funded,chart ++ `one_shift,sh ++ `offer,
    cb ++ `stitch_map,cb ++ `read,cb ++ `cost,dc ++ `applyOrder,dc ++ `admitted,dc ++ `redeem,
    sec ++ `power_table,sec ++ `excludes,sec ++ `enough]
  exclude env "retired second grid" #[`RampSingleBand.checked_at]
    #[`FiniteStock.buy,`FiniteStock.of_stage,`WireStock.normalize,wo,sec ++ `mean,sec ++ `purchase,
      ticket ++ `funded,`FiniteStock.CubeMean.insert,p ++ `Bought.payment]
  for n in #[`RampSingleBand.checked_at, `RampSingleBand.checked, `RampSingleBand.from_binary_tables] do
    checkAxioms n
    logInfo m!"{n} axioms {← Lean.collectAxioms n}"
  logInfo "CALLERS OK through the checked integer predicate and ordinary RH"

def audit : CoreM Unit := do
  let env ← getEnv
  front env
  interpretation env
  registration env
  absent env
  logInfo "REGISTERED OK for both finite trees, their interpretations and transfer"
  if env.contains `RampSingleBand.from_binary_tables then
    endpoints env
  else
    logInfo "Scope ends at Registered. Prepend import RH.RampMainSingle for the CALLERS checks."

end WireTreeReview

set_option maxHeartbeats 24000000 in
#eval WireTreeReview.audit


/- Additional checks for the programs and their actual justification.
   Append to FullTree.lean in the same non-module file. -/
namespace WireTreeReview

private def executableEdge (env : Environment) (root : Name) (need : Array Name) : CoreM Unit := do
  body env root need
  for n in need.push root do
    let c ← lookup env n
    unless (c matches .defnInfo _ | .opaqueInfo _) && !c.isUnsafe && !c.isPartial do
      throwError "Not a total definition at the numerical edge {root} to {n}"

def numeric : CoreM Unit := do
  let env ← getEnv
  let r := `ExactPrice.RationalOnly
  let c := r ++ `Certificate
  let t := `ExactPrice.Test
  let stock := `OAI.NumberTheory.ExtendedRiemannHypothesis.stock
  -- A finite table is generated by the solver. The checker replays a
  -- supplied list without running the solver or the validity proof.
  executableEdge env (r ++ `requests) #[r ++ `Request.emit]
  executableEdge env (r ++ `exclude) #[r ++ `sheet, r ++ `requests, t ++ `reject]
  executableEdge env (t ++ `reject) #[t ++ `run]
  executableEdge env (t ++ `run) #[t ++ `search, t ++ `casesOf]
  executableEdge env (c ++ `table) #[r ++ `sheet, r ++ `requests]
  executableEdge env (c ++ `system) #[c ++ `table, c ++ `name]
  executableEdge env (c ++ `issue) #[c ++ `system, c ++ `keys, t ++ `run]
  executableEdge env (c ++ `check) #[c ++ `system, c ++ `keys, c ++ `passes, c ++ `value]
  executableEdge env (c ++ `answer) #[c ++ `fetch]
  executableEdge env (c ++ `fetch) #[c ++ `value, c ++ `name]
  let noneOf := ban ++ #[deriv, frame, sale, flow ++ `single, plan ++ `paper_wall, stock,
    `Certified.Kit.seed_one, `RampSingleBand.checked_at, `RampSingleBand.checked,
    `RampSingleBand.from_binary_tables]
  exclude env "rational generating definitions" #[c ++ `issue, c ++ `answer, r ++ `exclude] noneOf
  exclude env "independent table check" #[c ++ `check]
    (noneOf ++ #[t ++ `run, t ++ `reject, c ++ `issue, c ++ `printed, c ++ `verified])
  -- The proof of successful generation has the reverse dependency pattern.
  body env `Disk.Binary.Lists.inhabited #[r ++ `populated, stock]
  body env (r ++ `populated) #[r ++ `stopping, r ++ `feasible]
  body env (r ++ `feasible) #[c ++ `passed, c ++ `confirmed, r ++ `exclude_iff]
  body env (c ++ `passed) #[c ++ `printed, c ++ `verified]
  body env (c ++ `printed) #[t ++ `finds, `Certified.RationalRead.LocalBound.FiniteDemand.prepared]
  body env (c ++ `verified) #[c ++ `passes_iff, t ++ `search_ok]
  body env (c ++ `confirmed) #[c ++ `passes_iff, c ++ `fetch_ok]
  body env (r ++ `exclude_iff) #[t ++ `reject_iff]
  uses env (t ++ `finds) #[t ++ `search_ok, t ++ `search_finds, `ExactPrice.sound, `ExactPrice.complete]
  uses env `RampSingleBand.checked_at #[`Disk.Binary.Lists.inhabited, r ++ `populated,
    c ++ `printed, c ++ `verified, c ++ `confirmed, t ++ `reject_iff, t ++ `finds]
  for n in #[c ++ `printed, c ++ `verified, c ++ `confirmed, t ++ `reject_iff, r ++ `populated] do
    checkAxioms n
  logInfo "NUMERIC OK for rational rejection, list generation, independent checking and use by checked_at"

end WireTreeReview

set_option maxHeartbeats 24000000 in
run_meta WireTreeReview.numeric
