import Tests.Support.Calibrated
import RH.Coefficients.Wires.HeatCook
import RH.Coefficients.Wires.FireExtra
import Lean.Util.FoldConsts

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
open Real

theorem wireValue_nonneg {r b : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    0 ≤ wireValue r b := by
  simpa [wireRate, card] using wire_rate_le hr hb Nat.zero_lt_one 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded Filter Panel Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount
open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/-- Largest total degree in the finite list for N dividers. -/
def cap (B a : ℚ) (N : ℕ) : ℕ := ⌈N*B/a⌉₊

/-- At most this many doublings suffice. -/
def last (B a ε : ℚ) : ℕ :=
  let s := limit ⌈B/a⌉₊ ⌈6*B/ε⌉₊
  s+s

def passes (B a ε : ℚ) (m : ℕ) : Bool :=
  decide (2*B*bits (cap B a (2^m)) < ((2^m:ℕ):ℚ)*ε)

theorem pass_last {B a ε : ℚ} (hb : 0 ≤ B) (he : 0 < ε) :
    passes B a ε (last B a ε) = true := by
  let N := 2^last B a ε
  have hm : 6*(B:ℝ) ≤ ⌈6*B/ε⌉₊*(ε:ℝ) := by
    exact_mod_cast (div_le_iff₀ he).mp (Nat.le_ceil (6*B/ε))
  have hk : cap B a N ≤ N*⌈B/a⌉₊ := by
    rw [cap,Nat.ceil_le,Nat.cast_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have t := enough (by exact_mod_cast hb : 0 ≤ (B:ℝ)) (by exact_mod_cast he) hm hk
  rw [passes,decide_eq_true_eq]
  exact_mod_cast t

/-- Search exponents 0,...,m. If all fail, return m. -/
def first (ok : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m+1 => let i := first ok m
           if ok i then i else m+1

theorem first_spec (ok : ℕ → Bool) (m : ℕ) :
    first ok m ≤ m ∧ (ok (first ok m) = true ∨ first ok m = m) ∧
    ∀ j < first ok m, ok j = false := by
  induction m with
  | zero => simp [first]
  | succ m ih =>
    rw [first]
    split
    · exact ⟨Nat.le_succ_of_le ih.1,Or.inl (by assumption),ih.2.2⟩
    · rename_i h
      have e := ih.2.1.resolve_left h
      refine ⟨le_rfl,Or.inr rfl,fun j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | l
      · rw [← e]
        simpa using h
      · exact ih.2.2 _ (l.trans_eq e.symm)

def exponent (B a ε : ℚ) := first (passes B a ε) (last B a ε)
def steps (B a ε : ℚ) := 2 ^ exponent B a ε

theorem first_passing {B a ε : ℚ} (hb : 0 ≤ B) (he : 0 < ε) :
    2*B*bits (cap B a (steps B a ε)) < (steps B a ε:ℚ)*ε ∧
    ∀ j < exponent B a ε, ((2^j:ℕ):ℚ)*ε ≤ 2*B*bits (cap B a (2^j)) := by
  have h := first_spec (passes B a ε) (last B a ε)
  refine ⟨?_,fun j hj => ?_⟩
  · have ok : passes B a ε (exponent B a ε) = true := by
      unfold exponent
      rcases h.2.1 with t|t
      · exact t
      · rw [t]; exact pass_last hb he
    exact of_decide_eq_true ok
  · simpa [passes] using h.2.2 j hj

def menuTable (B a ε : ℚ) :=
  table (steps B a ε) (cap B a (steps B a ε))

theorem rational_bound {B a ε : ℚ} (hb : 0 ≤ B) (ha : 0 < a) (he : 0 < ε)
    {A : ℝ} (hA : (a:ℝ) ≤ A) :
    let S := menuTable B a ε
    (∀ j ∈ S, 0 < j.1) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ B →
      ∃ j ∈ S, Word.wireValue r ((-A)) - (ε : ℝ)/2 < Word.wireRate r (-A) j.1 j.2 ∧
        Word.wireRate r (-A) j.1 j.2 ≤ Word.wireValue r (-A) := by
  have hn : 0 < steps B a ε := by unfold steps; positivity
  refine ⟨fun _ h => table_pos hn h,fun _ hr hu => ?_⟩
  apply at_length ((show 0 < (a:ℝ) by exact_mod_cast ha).trans_le hA) hn _ _ hr hu
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
    exact_mod_cast (div_le_iff₀ ha).mp (Nat.le_ceil (steps B a ε*B/a))
  · exact_mod_cast (first_passing (a:=a) hb he).1

end OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
abbrev wireSteps := WeightedCount.steps
abbrev wireTable := WeightedCount.menuTable
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

namespace HeatAudit

/-- The bound, all pairs and the verification of the list precede r. -/
theorem rational_menu {B a ε : ℚ} (hB : 0 < B) (ha : 0 < a) (he : 0 < ε) :
    let S := Word.wireTable B a ε
    (∀ j ∈ S, 0 < j.1) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ B →
      ∃ j ∈ S, Word.wireValue r (-(a : ℝ)) - (ε : ℝ)/2 < Word.wireRate r (-a) j.1 j.2 ∧
        Word.wireRate r (-a) j.1 j.2 ≤ Word.wireValue r (-a) := by
  exact WeightedCount.rational_bound hB.le ha he le_rfl

#eval (Word.wireSteps 1 1 2, (Word.wireTable 1 1 2).card)
def enumerate (N K : ℕ) := (List.range (K+1)).map fun k => (N,k)

example (N K : ℕ) : (enumerate N K).toFinset = WeightedCount.table N K := by
  ext j
  simp [enumerate, WeightedCount.table]

example (N K : ℕ) : (enumerate N K).length = K+1 := by simp [enumerate]

#eval Word.wireTable 1 1 8

/-- The dynamic family gives an actual live sector for each selected entry. -/
theorem dynamic {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
    {R : Type} [CommRing R] (S : BoseInsertion.Cook R K G v₀) (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) =
      showRows G (fun _ : Unit => fun u => Word.wireValue (S.P.length u 0 d.site) (d.b/S.t)) :=
  S.wire_rows _ S.P.variableWire c d hd

end HeatAudit

#print axioms WeightedCount.first_passing
#print axioms WeightedCount.rational_bound
#print axioms HeatAudit.rational_menu
#print axioms Word.wireValue_nonneg
#print axioms Word.wireValue_le
#print axioms Word.wireValue_mul
#print axioms WeightedCount.wire_fixed
#print axioms Word.wire_menu
#print axioms Word.wire_rows
#print axioms Graded.heat_value_rows
#print axioms Graded.heat_value
#print axioms Bose.fire_model_wire_rows
#print axioms Bose.fire_model_wire
#print axioms Bose.fire_empty
#print axioms BoseInsertion.Cook.wire_bounded
#print axioms HeatAudit.dynamic

open Lean
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let pre := `OAI.NumberTheory.ExtendedRiemannHypothesis
  let dyn := [``WeightedCount.flow, ``WeightedCount.stopped,
    ``WeightedCount.sandwich, ``WeightedCount.wire_fixed, ``Word.wire_menu, ``Word.wire_rows,
    ``Graded.heat_value_rows, ``Bose.fire_model_wire_rows]
  let calibrated := [``PriceDescent.Window.Family.Calibrated, ``PriceDescent.Window.Family.fixedWire,
    ``Bose.fire_model_wire, ``Graded.heat_value]
  for (root, required, forbidden) in [
      (``HeatAudit.dynamic, dyn ++ [``PriceDescent.Window.Family.variableWire,
        ``BoseInsertion.Cook.wire_rows], calibrated),
      (``Bose.fire_empty, dyn ++ [``PriceDescent.Window.Family.length_self,
        ``PriceDescent.Window.Family.variableWire], calibrated),
      (``BoseInsertion.Cook.wire_bounded, dyn ++ [``Word.wireValue_le], calibrated),
      (``Bose.fire_model_wire, dyn ++ [``PriceDescent.Window.Family.fixedWire], []),
      (``HeatAudit.rational_menu, [``WeightedCount.first_passing,
        ``WeightedCount.wire_fixed, ``WeightedCount.sandwich], [])] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "Missing {n}"
      for m in d.getUsedConstantsAsSet.toList do
        if m == `sorryAx || m == `RiemannHypothesis then throwError "Unexpected {m}"
        if pre.isPrefixOf m || m.toString.contains "HeatAudit." then todo := todo.push m
    for name in required do
      unless seen.contains name do throwError "{root} bypassed {name}"
    for name in forbidden do
      if seen.contains name then throwError "{root} relies on {name}"
    logInfo m!"Verified the required and excluded dependencies of {root}."
