import Tests.Support.Denominator
import RH.Digits.Arithmetic.WeightBound
import RH.Digits.Tables.WeightTripleChoice
import RH.Digits.Tables.WeightTableTerms
import Lean

open Lean

/-! Local checks use the same small examples as tools/Test. They do not
assume that these numbers meet the full parameter inequalities. -/

namespace UniformDigits.Weight.Runtime
open OneCompute OnePolynomial Finset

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
  if n = 0 then a.w.y else if n < r a.m a.h then (a.w.pick (n-1) : ℤ) else 0

private def C (n : ℕ) : ℤ :=
  (∑ i ∈ range n, OneCompute.choose n i * (-(a.gamma * a.w.x + a.w.A))^(n-i) * a.S i) + a.S n

private def subtotal (n : ℕ) : ℤ :=
  ∑ k ∈ range a.h, OneCompute.choose n k * (a.w.A:ℤ)^k * a.C (n-k)

private def gain : ℤ :=
  let W := weights a.m a.h
  ∑ n ∈ Ico (K a.m a.h) (r a.m a.h + 1), OneCompute.read W n * a.gamma ^ (r a.m a.h - n) *
    (a.S n + factor a.m a.h a.w.x n * a.subtotal n)

private def change : ℤ :=
  let W := weights a.m a.h
  ∑ n ∈ Ico (K a.m a.h) (r a.m a.h + 1), OneCompute.read W n * a.gamma ^ (r a.m a.h - n) *
    delta a.w.A a.h a.S n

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

private def cells (x : ℕ → ℤ) := (List.range (r a.m a.h + 1)).map x
end Sample

private def early : Sample :=
  ⟨2,1,1,2,⟨true,true,1,[4,13]⟩,[Table.Triple.value 1 3 (0,4),⟨0,4⟩]⟩
private def late : Sample :=
  ⟨2,2,1,6,⟨true,true,1,[0,0,3,0,21]⟩,[Table.Triple.value 1 1 (0,1),⟨0,1⟩]⟩

#guard early.w.pick 0 == 4 && early.w.pick 1 == 13 && early.w.pick 2 == 0
#guard late.w.pick 2 == 3 && late.w.pick 4 == 21 && late.w.pick 5 == 0
#guard early.cells early.S == [1,4,0]
#guard early.cells early.C == [1,1,-15]
#guard early.cells (BinomialRow.mix 3 early.C) == early.cells early.S
#guard early.change == -7
#guard early.den == 4
#guard (early.gain,early.u,early.src) == (15,13,11)
#guard early.parts == [4,-3,0]
#guard List.ofFn (triple early.xy (Table.Triple.value 1 2 (3,2))) == [-1,-1,3]
#guard cut early.src (picks early.t 1).left == (4,7)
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
#guard late.cells late.S == [1,0,0,3,0,0]
#guard late.cells late.C == [1,-3,9,-24,45,27]
#guard late.cells (BinomialRow.mix 3 late.C) == late.cells late.S
#guard late.cells late.subtotal == [1,-2,3,3,-51,252]
#guard late.cells (BinomialRow.part 1 2 late.C) == late.cells late.subtotal
#guard [3,4,5].map (delta 1 2 late.S) == [2,-3,-26]
#guard late.change == 14
#guard late.den == 32
#guard (late.gain,late.u,late.src) == (18,21,-14)
#guard late.parts == [1,0,0]
#guard cut late.src late.u.toNat == (21,-35)
#guard cut late.src (picks late.t 1).left == (1,-15)
#guard (late.u + late.change, ((picks late.t 1).left : ℤ) + late.change) == (35,15)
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


#guard early.answer.z - late.answer.z == -17
#guard 4*Program.digit 2 2 early.answer.z early.answer.e +
   64*Program.digit 6 5 (-late.answer.z) (-late.answer.e) == 72
#guard Program.correction 2 2 early.answer.e + Program.correction 6 5 (-late.answer.e) == -89

end UniformDigits.Weight.Runtime

namespace UniformDigits.Weight.Table.Terms
open Program
variable {v : BinaryCompute.Params} {n : ℕ} {I : Type} (T : Terms v n I) (l : Fin n) (a : I)

theorem error_bounds : -2 * (2:ℤ)^v.j < T.E l a ∧ T.E l a ≤ 0 := by
  have hd : 0 < 2 * den v := mul_pos (by decide) (den_pos v)
  have top := Int.emod_lt_of_pos (T.signed OneCompute.Answer.e l a) hd
  have low := Int.emod_nonneg (T.signed OneCompute.Answer.e l a) hd.ne'
  have hm : (0:ℤ) < 2^(v.j-expo v) := by positivity
  unfold E correction
  refine ⟨?_, neg_nonpos.mpr (mul_nonneg hm.le low)⟩
  have h := mul_lt_mul_of_pos_left top hm
  rw [mul_left_comm,den_scale] at h
  exact (by rw [neg_mul]; exact neg_lt_neg h)

/-- Bound the signed sums first. A difference of two one-pair ranges
need not contain the new coefficient. -/
theorem lane_bounds {F A : ℤ}
    (hf : |T.signed OneCompute.Answer.f l a| ≤ F)
    (he : |T.signed OneCompute.Answer.e l a| ≤ A) :
    -F - 2 * (A / (2 * den v)) ≤ T.o l a ∧ T.o l a ≤ F - 2 * ((-A) / (2 * den v)) := by
  have hd : 0 < 2 * den v := mul_pos (by decide) (den_pos v)
  rw [abs_le] at hf he
  have lo := Int.ediv_le_ediv hd he.1
  have hi := Int.ediv_le_ediv hd he.2
  rw [o_eq]
  omega

#guard Program.digit 2 2 134 (-14) == 34
#guard Program.digit 2 2 67 (-7) - Program.digit 2 2 (-67) 7 == 32

/-- The lane coefficient is the least integer of the required parity
whose scaled value covers the signed sum. -/
theorem least_adjusted :
    IsLeast {c : ℤ | 2 ∣ c - T.signed OneCompute.Answer.f l a ∧ T.z l a ≤ 2^v.j * c}
      (T.o l a) := by
  have hb := T.error_bounds l a
  rw [E_eq] at hb
  have hc := T.o_eq l a
  refine ⟨⟨by rw [hc]; omega,sub_nonpos.mp hb.2⟩,?_⟩
  rintro c ⟨hpar,hz⟩
  by_contra! h
  have gap : c+2 ≤ T.o l a := by omega
  have hgap := mul_le_mul_of_nonneg_left gap (show (0:ℤ) ≤ 2^v.j by positivity)
  rw [mul_add] at hgap
  linarith only [hz, hgap, hb.1]

#print axioms Program.leaves
#print axioms parity
#print axioms E_eq
#print axioms lane_bounds
#print axioms least_adjusted

end UniformDigits.Weight.Table.Terms

open UniformDigits
set_option maxHeartbeats 18000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  let roots := [``Weight.Program.run, ``Weight.Program.finish, ``Weight.Program.correction,
    ``Weight.Program.digit, ``Weight.Program.value,
    ``Weight.Program.gain, ``Weight.Program.den, ``Weight.Program.input, ``Weight.Program.split,
    ``Weight.Program.firstEnd, ``Weight.Program.e, ``Weight.Program.f, ``Weight.Program.leaf,
    ``Weight.Program.S, ``Weight.Program.C, ``OneCompute.Input.pick, ``Weight.Program.subtotal, ``Weight.triple,
    ``OneCompute.weights, ``OneCompute.cut, ``Weight.Table.Triple.value, ``Weight.Program.prior,
    ``Weight.Program.expo, ``Weight.Budget.T, ``Weight.Budget.Tfinal, ``Weight.Budget.leftSize]
  let retired := [`UniformDigits.Weight.Program.base, `UniformDigits.Weight.Program.last,
    `UniformDigits.Weight.weigh, `UniformDigits.Weight.Program.shift, `UniformDigits.Weight.Program.width,
    `UniformDigits.Tape, `UniformDigits.TapeCompute]
  let mut seen : NameSet := {}
  let mut ext : NameSet := {}
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if (`Classical).isPrefixOf n || (`Real).isPrefixOf n || retired.any (·.isPrefixOf n) then
      throwError "Retired or non-numerical IR {n}"
    let some d := IR.findEnvDecl env n | throwError "No IR {n}"
    if d.getInfo.sorryDep?.isSome then throwError "incomplete IR {n}"
    if n == ``Weight.Program.finish then
      unless (d.params.filter (·.ty != .erased)).size == 6 do throwError "unexpected inputs for finish"
    if n == ``OneCompute.Input.pick || n == ``Weight.Budget.T then
      unless (d.params.filter (·.ty != .erased)).size == 2 do throwError "unexpected inputs for {n}"
    if n == ``Weight.Program.input || n == ``Weight.Program.split then
      unless (d.params.filter (·.ty != .erased)).size == 3 do throwError "unexpected inputs for {n}"
    match d with
    | .extern .. =>
      unless allowed.contains n.toString do throwError "unlisted external {n}"
      ext := ext.insert n
    | _ => _root_.Pure.pure ()
    for dep in IR.collectUsedDecls env [d] do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"{roots.length} integer roots, {seen.size} IR declarations, {ext.size} listed externals"
