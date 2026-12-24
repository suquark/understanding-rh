import RH.Digits.Arithmetic.WeightBound
import RH.Digits.Correction.WeightRead
import RH.Digits.Tables.WeightTripleChoice
import RH.Digits.Tables.WeightTableRows
import RH.Digits.Tables.WeightTableTerms
import Lean.Compiler.IR
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

namespace UniformDigits.Weight.Runtime
open OneCompute OnePolynomial Finset BinomialRow

/- Supply m, h, ν and j explicitly for the two small integer examples.
The equality below checks the computation against the program for each
admissible parameter set. No small instance of its size hypotheses is used. -/
private structure Sample where
  m : ℕ
  h : ℕ
  ν : ℕ
  j : ℕ
  w : Input
  t : Fan

namespace Sample
variable (a : Sample)
private def gamma : ℤ := 2 ^ a.ν
private def expo := a.ν * r a.m a.h
private def den : ℤ := 2 ^ a.expo
private def S (n : ℕ) : ℤ :=
  if n = 0 then a.w.y else if n < r a.m a.h then a.w.pick (n-1) else 0

private def C (n : ℕ) : ℤ :=
  (∑ i ∈ range n, choose n i * (-(a.gamma*a.w.x+a.w.A))^(n-i) * a.S i) + a.S n

private def subtotal (n : ℕ) : ℤ :=
  ∑ k ∈ range a.h, choose n k * (a.w.A:ℤ)^k * a.C (n-k)

private def gain : ℤ :=
  let W := weights a.m a.h
  ∑ n ∈ Ico (K a.m a.h) (r a.m a.h + 1), OneCompute.read W n * a.gamma ^ (r a.m a.h - n) *
    (a.S n + factor a.m a.h a.w.x n * a.subtotal n)

private def u : ℤ := a.w.pick (r a.m a.h - 1)
private def src : ℤ := a.gain - a.den * a.w.x * a.w.y
private def xy : ℤ := a.w.x * a.w.y

private def answer : Answer :=
  Program.finish a.j a.expo a.xy a.src (Program.f a.t) (a.u - (picks a.t 1).left)

private theorem agrees (p : OneParameters.Input) (w : Input) (t : Fan) :
    answer ⟨p.m,p.h,p.ν,p.j,w,t⟩ = Program.run p w t := rfl

private theorem agrees_leaf (p : OneParameters.Input) (w : Input) (t : Fan) (k : Fin 3) :
    triple (w.x*w.y) (picks t 0) k = Program.leaf p w t 0 k := rfl

private def parts := List.ofFn (triple a.xy (picks a.t 0))

private theorem agrees_rows (p : OneParameters.Input) (w : Input) (t : Fan) :
    let a : Sample := ⟨p.m,p.h,p.ν,p.j,w,t⟩
    a.S = Program.S p w ∧ a.C = Program.C p w ∧ a.subtotal = Program.subtotal p w ∧
    a.gain = Program.gain p w ∧ a.src = Program.value p w 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def cells (x : ℕ → ℤ) :=
  (List.range (r a.m a.h + 1)).map x

private def omitted : ℤ :=
  let W := weights a.m a.h
  ∑ n ∈ Ico (K a.m a.h) (r a.m a.h + 1),
    OneCompute.read W n * a.gamma^(r a.m a.h - n) * delta a.w.A a.h a.S n

private def readings : ℤ × ℤ :=
  ((a.u + a.omitted) % (2*a.den), ((picks a.t 1).left + a.omitted) % (2*a.den))

end Sample

private def early : Sample :=
  ⟨2,1,1,2,⟨true,true,1,[4,13]⟩,[Table.Triple.value 1 3 (0,4),⟨0,4⟩]⟩
private def late : Sample :=
  ⟨2,2,1,6,⟨true,true,1,[0,0,3,0,21]⟩,[Table.Triple.value 1 1 (0,1),⟨0,1⟩]⟩

#guard early.cells early.S == [1,4,0]
#guard early.cells early.C == [1,1,-15]
#guard early.cells (mix 3 early.C) == early.cells early.S
#guard early.cells early.subtotal == early.cells early.C
#guard (early.gain,early.u,early.src,early.omitted) == (15,13,11,-7)
#guard early.parts == [4,-3,0]
#guard List.ofFn (triple early.xy (Table.Triple.value 1 2 (3,2))) == [-1,-1,3]
#guard cut early.src (picks early.t 1).left == (4,7)
#guard early.readings == (6,5)
#guard early.answer = ⟨[1,11],4,9,7⟩

-- A single term below, at and above the threshold 2Λ.
#guard Program.finish 2 2 1 (-13) 1 7 = ⟨[1,-13],1,7,-3⟩
#guard Program.finish 2 2 1 (-13) 1 8 = ⟨[1,-13],1,8,-4⟩
#guard Program.finish 6 2 1 (-13) 1 9 = ⟨[1,-13],1,9,-80⟩
#guard Program.digit 2 2 (-3) 7 == 1 && Program.correction 2 2 7 == -7
#guard Program.digit 2 2 (-4) 8 == -1 && Program.correction 2 2 8 == 0
#guard Program.digit 6 2 (-80) 9 == -1 && Program.correction 6 2 9 == -16

-- Two positive terms cross the threshold together. Rounding separately would give 4.
#guard
  let p := Program.finish 2 2 1 17 4 7
  let q := Program.finish 2 2 0 0 0 7
  Program.digit 2 2 (p.z+q.z) (p.e+q.e) == 2 && Program.correction 2 2 (p.e+q.e) == -6

#guard weights 2 2 == [0,0,0,10,-15,6]
-- At the last row the input has already been computed. The new entry
-- selects the first piece of its split. Missing choices still give zero.
private def prefixOnly : Sample :=
  { late with w := { late.w with pieces := late.w.pieces.take 4 } }

#guard (List.range 7).map late.w.pick == [0,0,3,0,21,0,0]
#guard prefixOnly.src == late.src && prefixOnly.u == 0
#guard prefixOnly.cells prefixOnly.C == late.cells late.C

#guard late.cells late.S == [1,0,0,3,0,0]
#guard late.cells late.C == [1,-3,9,-24,45,27]
#guard late.cells (mix 3 late.C) == late.cells late.S
#guard late.cells late.subtotal == [1,-2,3,3,-51,252]
#guard late.cells (mix 2 late.subtotal) == [1,0,-1,5,-3,-26]
#guard late.cells (delta 1 2 late.S) == [0,0,-1,2,-3,-26]
#guard (late.gain,late.u,late.src,late.omitted) == (18,21,-14,14)
#guard late.parts == [1,0,0]
#guard cut late.src late.u.toNat == (21,-35)
#guard cut late.src (picks late.t 1).left == (1,-15)
#guard late.readings == (35,15)
#guard late.answer = ⟨[1,-14],1,20,24⟩
#guard Program.digit 6 5 late.answer.z late.answer.e == 1 &&
    Program.correction 6 5 late.answer.e == -40
#guard Program.digit 6 5 (-late.answer.z) (-late.answer.e) == 1 &&
    Program.correction 6 5 (-late.answer.e) == -88

-- Interchanging only the last two choices gives a negative retained difference.
private def reversed : Sample :=
  ⟨2,1,1,2,⟨true,true,1,[4,4]⟩,[Table.Triple.value 1 3 (0,4),⟨0,13⟩]⟩
#guard reversed.answer = ⟨[1,11],4,-9,25⟩
#guard Program.digit 2 2 reversed.answer.z reversed.answer.e == 8 &&
    Program.correction 2 2 reversed.answer.e == -7

-- All four pairs of choices for T = L = 1.
#guard (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
  let s := Table.Triple.value 1 1 (i,j)
  List.ofFn (triple (-1) s) == [(j.val:ℤ) - i.val, -1 - (j.val:ℤ), i.val]

-- Include h=0, both sides of h=n+1, and negative, zero and positive labels.
#guard [-2,0,3].all fun a => (List.range 9).all fun h =>
  (List.range 7).all fun n =>
    let s : ℕ → ℤ := fun k => (k:ℤ)^2 - 3*k + 1
    part a h (mix (-a) s) n == delta a h s n + s n &&
    mix 5 (part a h (mix (-(5+a)) s)) n == delta a h s n + s n

/-- A length-j history has one integer per row. All later choices are
zero. Each integer is within the bound for its own row. -/
theorem history_entries (v : Program.Params) (j : ℕ) (i : Table.State v j) :
    let w := Table.stageInput v j i
    w.pieces.length = j ∧ Budget.Picks v w ∧
      ∀ k, w.pick k = if h : k < j then (i.2 ⟨k,h⟩).val else 0 := by
  refine ⟨by simp [Table.stageInput],Table.stage_picks v j i,fun k => ?_⟩
  by_cases h : k < j
  · rw [dite_eq_left h,Table.pick_eq v j i h]
  simp [Input.pick, Table.stageInput, h]

/-- Conversely, every legal prefix is represented exactly once.
The lookup equality includes inputs with omitted trailing zeros. -/
theorem unique_history (v : Program.Params) (j : ℕ) (hj : j ≤ BinaryCompute.degree v)
    (w : Input) (ha : w.A < v.Q) (hw : Budget.Picks v w) :
    ∃! b : Table.History v j, ∀ k : Fin j,
      (Table.stageInput v j ((w.left,w.right,⟨w.A,ha⟩),b)).pick k = w.pick k := by
  let b : Table.History v j := fun k => ⟨w.pick k, by
    simpa only [Nat.add_sub_cancel] using
      hw (k.val+1) (Nat.succ_pos _) ((Nat.succ_le_of_lt k.isLt).trans hj)⟩
  refine ⟨b,fun k => Table.pick_eq v j _ k.isLt,?_⟩
  intro b' same
  funext k
  apply Fin.ext
  exact (Table.pick_eq v j ((w.left,w.right,⟨w.A,ha⟩),b') k.isLt).symm.trans (same k)

/-- The shorter history determines the next integer to cut. The last
entry supplies only the cut position, including on the final row. -/
theorem split_from_history (v : Program.Params) (j : ℕ) (hj : j < BinaryCompute.degree v)
    (i : Table.State v (j+1)) :
    Program.split v (Table.stageInput v (j+1) i) (j+1) =
      cut (Program.input v (Table.stageInput v j (Table.old v j i)) (j+1))
        (i.2 (Fin.last j)).val := by
  have prev := congrFun (Table.input_next v j (k:=j) le_rfl hj) i
  change Program.input v (Table.stageInput v (j+1) i) (j+1) =
    Program.input v (Table.stageInput v j (Table.old v j i)) (j+1) at prev
  have last : (Table.stageInput v (j+1) i).pick j = (i.2 (Fin.last j)).val :=
    Table.pick_eq _ _ _ (Nat.lt_succ_self j)
  rw [Program.split,Nat.add_sub_cancel,prev,last]

/-- Multiplicity and recovery start from the same integer L at every assignment. -/
theorem signal_row (v : Program.Params) {I : Type*} (w : I → Input) (i : I) (n : ℕ) :
    Program.C v (w i) n = mix (-(signal v w i)) (Program.S v (w i)) n := by
  rw [Program.C_eq,Program.L,Program.gamma_eq,signal]

/-- The omitted part of row n sees no row beyond n-h, including when
the lower index of the tail already exceeds n. -/
theorem tail_prefix (a : ℤ) (h n : ℕ) {s t : ℕ → ℤ}
    (agree : ∀ j, j+h ≤ n → s j = t j) : delta a h s n = delta a h t n := by
  unfold delta
  refine congrArg Neg.neg (sum_congr rfl fun k hk => ?_)
  obtain ⟨low,high⟩ := mem_Ico.mp hk
  unfold mix
  refine congrArg (_ * ·) (sum_congr rfl fun j hj => ?_)
  rw [agree j (by have := mem_range.mp hj; omega)]

theorem same_Y (v : Program.Params) {w z : Input} (n : ℕ) (lab : w.A = z.A)
    (earlier : ∀ j < n, Program.S v w j = Program.S v z j) :
    Program.Y v w n = Program.Y v z n := by
  rw [Program.Y,Program.Y,lab]
  split
  · rename_i hn
    unfold finalDelta
    refine sum_congr rfl fun i hi => ?_
    refine congrArg (_ * ·) (tail_prefix _ _ _ fun j hj => earlier j ?_)
    have := v.h_pos
    have := (mem_Ico.mp hi).2
    omega
  unfold source
  refine congrArg (_ * ·) (sum_congr rfl fun j hj => ?_)
  rw [earlier j (mem_range.mp hj)]

/-- Both terminal cuts use exactly the integer at the last split.
The arbitrary first piece records a read whose residue can be subtracted. -/
theorem shared_terminal (v : Program.Params) (w : Input) (t : Fan) :
    let n := r v.m v.h
    let u := Program.firstEnd v w
    let l := ((picks t 1).left : ℤ)
    let d := Program.Y v w n
    let M := 2 * Program.den v
    Program.input v w n = Program.value v w 1 ∧
    (∀ b : ℤ, b + d = -(Program.value v w 1 - b) + Program.B v w n) ∧
    ((u+d)%M - (l+d)%M)%M = Program.e v w t % M := by
  refine ⟨by simp [Program.input,Program.value],fun b => ?_,?_⟩
  · simp only [Program.Y, Program.value, ite_true, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    linarith only [Program.gain_delta v w]
  · rw [Int.emod_sub_emod,Int.sub_emod_emod,add_sub_add_right_eq_sub]
    rfl

end UniformDigits.Weight.Runtime

/- Read the complete residue and the earlier first piece. The interface no
longer asks for an enumeration of the assignments or separate lower bounds
on q. The actual price rules are checked in BitwiseAudit. -/
section
open UniformDigits
variable {I K : Type*} {q : ℤ} {H : PositiveRead.Rules K I q}
  {U N V R : K} {p y z b : I → ℤ}
example (hp : H.read U p) (hv : H.read V p)
    (h : ∀ a, H.support N a ≤ max (H.support U a) (H.support V a)) :
    H.read N p := Weight.Read.earlier_mod hp hv h

example (e : ℕ) (hp : H.read U p) (hy : H.read N y) (hz : H.read V z)
    (hb : H.read R (fun i => b i % q^e))
    (left : PositiveRead.Spoke (H.support N)) (right : PositiveRead.Spoke (H.support R))
    (eq : ∀ i, q^e ∣ p i + y i - (z i+b i))
    (cover : ∀ a, max (H.support N a) (H.support R a) ≤
      max (min (H.support U a) (H.support N a)) (min (H.support V a) (H.support R a))) :
    H.read (H.hull N R) (fun i => (p i+y i) % q^e) ∧ H.read R (fun i => z i % q^e) :=
  Weight.Read.row e rfl hp hy hz hb left right eq cover
end

/- Lock the common and scalar interfaces separately. -/
open Lean UniformDigits
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let common : Array (Name × UInt64) := #[
    (``Weight.factor,3625180765),
    (``Weight.Program.leaf,3863204807),
    (``Weight.Program.gamma,1756955637),
    (``Weight.Program.den,1756955637),
    (``Weight.Program.Params,3931117990),
    (``Weight.Program.expo,1620609869),
    (``Weight.Program.finish,4196992047),
    (``Weight.Program.run,3946684575),
    (``Weight.triple,2142839065),
    (``Weight.Program.L,436385811),
    (``Weight.Program.value,303786963),
    (``Weight.Program.gain,436385811),
    (``Weight.Program.firstEnd,436385811),
    (``Weight.Program.leaves,1409612323),
    (``Weight.Budget.gamma_abs,2513608625),
    (``Weight.Budget.bit_x,1677768941),
    (``Weight.Budget.bit_y,3057338285),
    (``Weight.Program.f,2852893933),
    (``Weight.Program.e,2556175130),
    (``Weight.Program.digit,1479296565),
    (``Weight.Program.correction,536199628),
    (``Weight.Table.Terms.o_eq,1554920392),
    (``Weight.Table.Terms.E_eq,4211458120),
    (``Weight.Table.Terms.parity,2122760682),
    (``Weight.Program.program_read,1081016303),
    (``BinomialRow.source,3575611597),
    (``BinomialRow.mix,3575611597),
    (``BinomialRow.part,2777403877),
    (``BinomialRow.mix_zero,2061110710),
    (``BinomialRow.mix_id,3691937738),
    (``BinomialRow.mix_eq,2778512134),
    (``BinomialRow.mix_mix,4105889131),
    (``BinomialRow.mix_part,3278221181),
    (``BinomialRow.map_mix,2787055523),
    (``BinomialRow.eval_mix,1948275405),
    (``Weight.core,3517015630),
    (``Weight.finalDelta,149324913),
    (``Weight.delta,1551492724),
    (``Weight.delta_add,2453159996),
    (``Weight.translated,4181221321),
    (``Weight.scaled_delta,161015196),
    (``Weight.late_delta,3133189614),
    (``Weight.Program.S,303786963),
    (``Weight.Program.C,303786963),
    (``Weight.Program.subtotal,303786963),
    (``Weight.Program.prior,303786963),
    (``Weight.Program.S_zero,1404606011),
    (``Weight.Program.S_end,2604439384),
    (``Weight.Program.prior_eq,1785163300),
    (``Weight.Program.C_eq,2416465064),
    (``Weight.Program.gain_eq,2510222044),
    (``Weight.Program.weighted_row,1830629822),
    (``Weight.Program.low_end,3659175775),
    (``Weight.Program.gain_delta,2741156646),
    (``Weight.Program.p,303786963),
    (``Weight.Program.q,303786963),
    (``Weight.Program.Y,303786963),
    (``Weight.Program.B,303786963),
    (``Weight.Program.coefficient,3570301692),
    (``Weight.Program.rowScale,847186728),
    (``Weight.Program.den_eq,482087391),
    (``Weight.Budget.S_bound,1829659214),
    (``Weight.Budget.source_bound,637481759),
    (``Weight.Budget.delta_bound,3515456637),
    (``Weight.Holds.read_residue,3235167693),
    (``Weight.Read.contribution,1375174972),
    (``Weight.Read.earlier_mod,3235758084),
    (``Weight.Read.preceding,2902043780),
    (``Weight.Read.row,2527231899)]
  let scalar : Array (Name × UInt64) := #[
    (``Weight.Program.split,2955206190),
    (``Weight.Program.input,303786963),
    (``Weight.Program.input_eq,1730130149),
    (``Weight.Program.split_eq,3992876441),
    (``Weight.Budget.terminal_bound,3351896350),
    (``Weight.Budget.program_legal,800503820),
    (``Weight.Holds.pieces,1436312610),
    (``Weight.Holds.earlier,2648621033),
    (``Weight.Holds.residues,2945267383),
    (``Weight.Holds.end_sum,3548532692),
    (``OneCompute.Input.pieces,1507424708),
    (``OneCompute.Input.pick,2753550392),
    (``Weight.Table.Choice,3475195401),
    (``Weight.Table.History,3475195401),
    (``Weight.Table.stageInput,2637973883),
    (``Weight.Table.stage_picks,1910547600),
    (``Weight.Table.pick_eq,3358172964),
    (``Weight.Table.input_next,3190209450),
    (``Weight.Table.splitHistory,3784759136),
    (``Weight.Program.input_agree,3722102068),
    (``Weight.Budget.T,3520929773),
    (``Weight.Budget.Picks,3132078143)]
  for (n,h) in common ++ scalar do
    let some ci := env.find? n | throwError "missing {n}"
    unless ci.type.hash == h do throwError "different type for {n}, {ci.type.hash} vs {h}"
  logInfo m!"{common.size} common and {scalar.size} single-entry signatures verified"
  let retired := #[`UniformDigits.Weight.Program.half,`UniformDigits.Weight.Program.otherEnd,`UniformDigits.Weight.Program.kept,`UniformDigits.Weight.Program.end_eq,`UniformDigits.Weight.Program.split_end,`UniformDigits.Weight.Program.full_eq,`UniformDigits.Tape.iter,`UniformDigits.Tape.iter_base,`UniformDigits.Tape.iter_succ,`UniformDigits.Tape.iter_zero,`UniformDigits.Tape.map_iter,`UniformDigits.Tape.mix_succ,`UniformDigits.Tape.read_iter,`UniformDigits.Tape.step,`UniformDigits.Weight.Program.gain_early,`UniformDigits.Weight.weigh_step,`UniformDigits.Weight.weigh_succ,
    `UniformDigits.Tape.source, `UniformDigits.Tape.Rows, `UniformDigits.Tape.Vec,
    `UniformDigits.Tape.mix, `UniformDigits.Tape.remove, `UniformDigits.Tape.row_table,
    `UniformDigits.Tape.action_affine_pow, `UniformDigits.Tape.read_source, `UniformDigits.Tape.read_earlier,
    `UniformDigits.TapeCompute.rowSource, `UniformDigits.Weight.weigh,
    `UniformDigits.Weight.Program.shift, `UniformDigits.Weight.Program.mix_C,
    `UniformDigits.Weight.Program.S_at0, `UniformDigits.Weight.Program.C_at0,
    `UniformDigits.Weight.Program.S_above, `UniformDigits.Weight.Program.C_above,
    `UniformDigits.Weight.Program.width, `UniformDigits.Weight.Table.Bank,
    `UniformDigits.Weight.Table.banks, `UniformDigits.Weight.Table.Column, `UniformDigits.Weight.Table.RowSlot]
  for n in retired do
    if env.contains n then throwError "retired declaration still present {n}"
  for m in [`Binomial,`RH.Digits.Rows.Tape,`RH.Digits.Rows.TapeBinomial,
      `RH.Digits.Rows.TapeCompute,`RH.Digits.Correction.TapeRead] do
    if env.header.moduleNames.contains m then throwError "retired import {m}"
  logInfo m!"{retired.size} old names absent"
  for (root,required) in [
      (``Weight.Runtime.split_from_history,[``Weight.Table.input_next,``Weight.Program.input_agree,
         ``Weight.Table.pick_eq,``Weight.Program.split,``OneCompute.Input.pick]),
      (``Weight.Program.gain_delta,[``BinomialRow.mix_mix,``BinomialRow.mix_part,``Weight.delta_add,
         ``Weight.Program.C_eq,``Weight.Program.low_end,``Weight.scaled_delta,``OnePolynomial.B_self]),
      (``Weight.Budget.program_legal,[``Weight.Budget.terminal_bound,``Weight.Budget.source_bound,
         ``Weight.Budget.delta_bound,``Weight.Budget.S_bound,``Weight.Program.gain_delta]),
      (``Weight.Program.program_read,[``Weight.Program.weighted_row,``Weight.translated,
         ``BinomialRow.mix_mix,``BinomialRow.mix_eq,``Weight.Program.C_eq]),
      (``Weight.Table.Terms.parity,[``Weight.Table.Terms.o_eq,``Weight.Table.Terms.z_sub,
         ``Weight.Table.Terms.signed,``Weight.Program.finish,``Weight.Program.digit,``Weight.Program.correction]),
      (``Weight.Holds.read_residue,[``Weight.Read.earlier_mod,``Weight.Read.contribution,``Weight.Read.preceding,
         ``Weight.Holds.on_previous,``Weight.Holds.end_sum,``Weight.Holds.residues,``Weight.Program.gain_delta]),
      (``Weight.Holds.end_sum,[``Weight.Read.row,``Weight.Program.gain_delta]),
      (``Weight.Holds.residues,[``Weight.Read.row,``Weight.Program.program_read])] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "missing reference {n}"
      if ci.isPartial || ci.isUnsafe then throwError "non-total reference {n}"
      for d in ci.getUsedConstantsAsSet.toList do
        if d == `sorryAx || d == `RiemannHypothesis then throwError "unexpected dependency {d}"
        if (`UniformDigits).isPrefixOf d then todo := todo.push d
    for d in required do unless seen.contains d do throwError "{root} does not call {d}"
    for a in ← Lean.collectAxioms root do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"
    logInfo m!"{root}, {required.length} required calls reached"
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  let roots := [``Weight.Program.run, ``Weight.Program.input, ``Weight.Program.prior]
  for root in roots do
    let mut seen : NameSet := {}
    let mut ext : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let forbidden := [`Real, `Classical, `Quot, `Quotient, `Polynomial, `UniformDigits.BinomialRow, `UniformDigits.Tape, `Nat.choose]
      if forbidden.any (·.isPrefixOf n) then throwError "unexpected operation {n} from {root}"
      let some d := IR.findEnvDecl env n | throwError "no IR for {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid dependency {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external {n}"
        ext := ext.insert n
      | _ => pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do todo := todo.push dep
    unless seen.contains ``Weight.Program.prior do throwError "prior omitted in {root}"
    unless seen.contains ``OneCompute.Input.pick do throwError "input list omitted in {root}"
    unless seen.contains ``OneCompute.choose do throwError "choose omitted in {root}"
    logInfo m!"{root}, {seen.size} compiled declarations, {ext.size} listed externals"

#print axioms Weight.Runtime.history_entries
#print axioms Weight.Runtime.unique_history
#print axioms Weight.Runtime.split_from_history
#print axioms Weight.Runtime.signal_row
#print axioms Weight.Runtime.same_Y
#print axioms Weight.Runtime.shared_terminal
#print axioms Weight.Program.gain_delta
#print axioms Weight.Budget.program_legal
#print axioms Weight.Program.program_read
#print axioms Weight.Holds.read_residue
