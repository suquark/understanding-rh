import Tests.Support.Denominator
import RH.Digits.Arithmetic.WeightBound
import RH.Digits.Correction.WeightBinaryReadTerms
import Lean.Util.FoldConsts

/-! Compare the literal polynomial in the manuscript to the integer
program. The implementation stores the coefficients at scale one. -/
namespace UniformDigits.FinalPolynomials
noncomputable section
open Polynomial Finset OnePolynomial Weight BinomialRow
variable (v : OneParameters.Input) (w : OneCompute.Input)
local notation "R" => r v.m v.h
local notation "g" => Program.gamma v

/-- Both choices of h give the indicated power of the normalized polynomial. -/
theorem endpoints :
    P v.m v.h = (Flat.P (2*v.h-1))^(v.m/v.h) := by
  rcases v.endpoints with h|h
  · have e : Flat.P 1 = X := by
      rw [Flat.P, show Flat.r 1 = 1 from rfl, Nat.Ico_succ_singleton, sum_singleton]
      simp [Flat.term]
    simp [h,e]
  rw [h, P_self v.m_pos, Nat.div_self v.m_pos, pow_one]

def F : ℤ[X] := ∑ a ∈ Ico (K v.m v.h) (R+1),
  C (Nat.choose R a : ℤ) * (X^a * (C g - X)^(R-a))

def E : ℤ[X] := if v.h = v.m then -(F v).comp (-X) - F v else 0

def low : ℤ[X] := if v.h = 1 then (X + C g)^R - X^R - C (g^R) else 0

private theorem scale (p : ℤ[X]) (a : ℤ) (i : ℕ) :
    (p.comp (C a * X)).coeff i = p.coeff i * a^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n b =>
    rw [monomial_comp,mul_pow,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul_X_pow,← C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow]
    by_cases hi : i=n <;> simp [hi]

private theorem cancel {p q : ℤ[X]} (eq : p.comp (C g * X) = q.comp (C g * X)) : p = q := by
  ext i
  have e := congrArg (fun b : ℤ[X] => b.coeff i) eq
  rw [scale,scale] at e
  exact mul_right_cancel₀ (pow_ne_zero _ (Program.gamma_pos v).ne') e

theorem normalized : (F v).comp (C g * X) = C (g^R) * P v.m v.h := by
  rw [F, P, Polynomial.sum_comp, Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h := Nat.le_of_lt_succ (mem_Ico.mp ha).2
  rw [Flat.term,mul_comp,C_comp,mul_comp,pow_comp,X_comp,pow_comp,sub_comp,C_comp,X_comp,
    show C g - C g * X = C g * (1-X) by ring,mul_pow,mul_pow,map_pow]
  rw [show (C g)^R = C g ^ a * C g ^ (R-a) by rw [← pow_add,Nat.add_sub_of_le h]]
  ring

theorem coeff (i : ℕ) (hi : i ≤ R) : (F v).coeff i = b v.m v.h i * g^(R-i) := by
  have e := congrArg (fun p : ℤ[X] => p.coeff i) (normalized v)
  rw [scale,coeff_C_mul] at e
  apply mul_right_cancel₀ (pow_ne_zero i (Program.gamma_pos v).ne')
  rw [e,mul_assoc,← pow_add,Nat.sub_add_cancel hi,b,mul_comm]

private theorem shifted : (F v).comp (X+C g) = C (g^R) + F v + E v + low v := by
  rcases v.endpoints with h|h
  · have hne : v.h ≠ v.m := by rw [h]; exact (show 1<v.m from v.q_two.trans v.q_le_m).ne
    have hf : F v = X^R := by simp [F,h]
    rw [E, ite_eq_right hne,low,ite_eq_left h,hf,pow_comp,X_comp]
    ring
  have hne : v.h ≠ 1 := by rw [h]; exact (show 1<v.m from v.q_two.trans v.q_le_m).ne'
  rw [E,ite_eq_left h,low,ite_eq_right hne,add_zero]
  apply cancel v
  have hl := congrArg (fun p : ℤ[X] => p.comp (X+1)) (normalized v)
  have hr := congrArg (fun p : ℤ[X] => p.comp (-X)) (normalized v)
  rw [comp_assoc, mul_comp, C_comp, X_comp, mul_comp,C_comp,
    show P v.m v.h = Flat.P (2*v.m-1) by rw [h,P_self v.m_pos],
    Flat.translate_one (show 0<2*v.m-1 by have := v.m_pos; omega)] at hl
  rw [comp_assoc, mul_comp, C_comp, X_comp, mul_comp,C_comp,
    show P v.m v.h = Flat.P (2*v.m-1) by rw [h,P_self v.m_pos]] at hr
  rw [comp_assoc,add_comp,X_comp,C_comp,add_comp,add_comp,C_comp,sub_comp,neg_comp,
    comp_assoc, neg_comp, X_comp,← mul_neg,hr,
    show C g * X + C g = C g * (X+1) by ring,hl]
  ring

theorem bit :
    (F v).comp (X + C (g*w.x)) = C (g^R*w.x) + F v + C w.x * E v + C w.x * low v := by
  rcases w.is_bit with h|h
  · simp [h]
  simpa [h] using shifted v

theorem E_coeff (n : ℕ) : (E v).coeff n =
    if v.h = v.m then -(F v).coeff n * (-1)^n - (F v).coeff n else 0 := by
  have e := scale (F v) (-1) n
  rw [map_neg, map_one, neg_one_mul] at e
  rw [E]
  split <;> simp [e]

theorem E_last : (E v).coeff R = 0 := by
  rw [E_coeff]
  split
  · rename_i h
    rw [h,r_self v.m_pos,show 4*v.m-3 = 2*(2*v.m-2)+1 by have := v.m_pos; omega,
      pow_succ (-1 : ℤ),pow_mul]
    norm_num
  rfl

theorem F_support {i : ℕ} (hi : i ∉ Ico (K v.m v.h) (R+1)) :
    (F v).coeff i = 0 := by
  have h : (P v.m v.h).coeff i = 0 := by
    rcases v.endpoints with h|h
    · rw [h,K_one,r_one] at hi
      rw [h,P_one,coeff_X_pow,ite_eq_right (show i ≠ v.m by simp only [mem_Ico] at hi; omega)]
    rw [h,K_self v.m_pos,r_self v.m_pos] at hi
    rw [h,P_self v.m_pos]
    by_cases low : i < 2*v.m-1
    · exact Flat.low low
    apply coeff_eq_zero_of_natDegree_lt
    exact (Flat.degree_bound _).trans_lt (by simp only [mem_Ico] at hi; unfold Flat.r; omega)
  have e := congrArg (fun p : ℤ[X] => p.coeff i) (normalized v)
  rw [scale,coeff_C_mul,h,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (Program.gamma_pos v).ne')

theorem E_support {i : ℕ} (hi : i ∉ Ico (K v.m v.h) R) :
    (E v).coeff i = 0 := by
  by_cases h : i = R
  · rw [h,E_last]
  have hf : i ∉ Ico (K v.m v.h) (R+1) := by simp only [mem_Ico] at hi ⊢; omega
  simp [E_coeff,F_support v hf]

theorem low_terms : low v = ∑ i ∈ Ico 1 (K v.m v.h),
    C (Program.coefficient v R i * Program.rowScale v i) * X^i := by
  by_cases h : v.h = 1
  · have hR := v.m_pos.trans_le v.row_bounds.1
    rw [low,ite_eq_left h,show K v.m v.h = R by simp [h],add_pow,sum_range_succ,
      sum_range_eq_add_Ico _ hR]
    have terms : (∑ i ∈ Ico 1 R, X^i * (C g)^(R-i) * (Nat.choose R i : ℤ[X])) =
        ∑ i ∈ Ico 1 R, C (Program.coefficient v R i * Program.rowScale v i) * X^i := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨pos,lt⟩ := mem_Ico.mp hi
      have even : (2:ℤ) ∣ (Nat.choose R i : ℤ) := by
        have hm : R = 2^(v.J*v.t) := by rw [h,r_one,v.digits,v.binary]
        rw [hm] at lt ⊢
        exact Int.natCast_dvd_natCast.mpr (Nat.prime_two.dvd_choose_pow (Nat.ne_of_gt pos) lt.ne)
      rw [Program.coefficient,ite_eq_left rfl,ite_eq_left h,Program.rowScale,
        ← mul_assoc,Int.ediv_mul_cancel even,map_mul,map_pow,C_eq_natCast]
      ring
    rw [terms]
    simp
  simp [low,h,Program.coefficient]

/-- The centre keeps k = 0,...,h−1. The ordinary rows have no extra
index. All dependence on the label is in this finite sum. -/
def V (n : ℕ) : ℤ := part (w.A:ℤ) v.h (Program.C v w) n

theorem subtotal (n : ℕ) : Program.subtotal v w n = V v w n := by
  simp only [Program.subtotal,V,part,OneCompute.choose_eq]

theorem V_zero : V v w 0 = w.y := by
  rw [V,part,sum_eq_single_of_mem 0 (mem_range.mpr v.h_pos)]
  · simp [Program.C_eq,Program.S_zero]
  · intro k _ hk
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]

theorem gain :
    Program.gain v w = ∑ i ∈ Ico (K v.m v.h) (R+1),
      ((F v).coeff i * Program.S v w i - (F v).coeff i * V v w i -
       w.x * (E v).coeff i * V v w i) := by
  rw [Program.gain_eq,core]
  refine sum_congr rfl fun i hi => ?_
  rw [E_coeff,coeff v i (Nat.le_of_lt_succ (mem_Ico.mp hi).2),Int.cast_id,Weight.factor,V]
  split <;> ring

theorem Y :
    finalDelta v.m v.h g w.A (Program.S v w) =
      ∑ i ∈ Ico (K v.m v.h) (R+1), (F v).coeff i *
        delta w.A v.h (Program.S v w) i :=
  sum_congr rfl fun i hi => by rw [coeff v i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)]

theorem low_read :
    Program.B v w R = w.x * ∑ i ∈ Ico 1 (K v.m v.h), (low v).coeff i * V v w i := by
  rw [Program.B]
  by_cases h : v.h = 1
  · rw [show K v.m v.h = R by simp [h]]
    refine congrArg (w.x * ·) (sum_congr rfl fun i hi => ?_)
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    rw [Program.low_end v w hi, ite_eq_left h, low, ite_eq_left h, coeff_sub,coeff_sub,
      coeff_X_add_C_pow,coeff_X_pow,coeff_C]
    rw [h] at up
    simp only [V,part,h,sum_range_one,Nat.choose_zero_right,Nat.cast_one,pow_zero,
      one_mul,Nat.sub_zero,ite_eq_right up.ne,ite_eq_right (show i ≠ 0 by omega)]
    ring
  simp [low,h,Program.coefficient]

/-- Pair coefficients directly with a scalar sequence. -/
def readTable (U : ℕ → ℤ) : ℤ[X] →+ ℤ where
  toFun p := p.sum fun i a => a * U i
  map_zero' := by simp
  map_add' _ _ := sum_add_index _ _ _ (by simp) (by simp [add_mul])

theorem pairing (U : ℕ → ℤ) (p : ℤ[X]) (t : Finset ℕ)
    (hp : ∀ i ∉ t, p.coeff i = 0) :
    readTable U p = ∑ i ∈ t, p.coeff i * U i := by
  change ∑ i ∈ p.support, p.coeff i * U i = _
  exact sum_subset (fun i hi => by_contra (fun h => (mem_support_iff.mp hi) (hp i h)))
    (fun i _ hi => by simp [notMem_support_iff.mp hi])

local notation "s" => Ico (K v.m v.h) (R+1)

theorem G_table :
    Program.gain v w = readTable (Program.S v w) (F v) -
      readTable (V v w) (F v) - w.x * readTable (V v w) (E v) := by
  have hf : ∀ i ∉ s, (F v).coeff i = 0 := fun _ => F_support v
  have he : ∀ i ∉ s, (E v).coeff i = 0 := by
    intro i hi
    exact E_support v (by simp only [mem_Ico] at hi ⊢; omega)
  rw [gain,pairing _ _ _ hf,pairing _ _ _ hf,pairing _ _ _ he,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_assoc w.x]

theorem low_product :
    readTable (V v w) (low v) = readTable (Program.C v w) (low v) := by
  by_cases h : v.h=1
  · have short : V v w = Program.C v w := by
      funext i
      simp [V,part,h]
    rw [short]
  simp [low,h]

theorem B_table :
    Program.B v w R = w.x * readTable (V v w) (low v) := by
  have hp : ∀ i ∉ Ico 1 (K v.m v.h), (low v).coeff i = 0 := by
    intro i hi
    rw [low_terms,finsetSum_coeff]
    refine sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul_X_pow,ite_eq_right (show i ≠ j from fun e => hi (e ▸ hj))]
  rw [low_read,pairing _ _ _ hp]

theorem Y_table :
    finalDelta v.m v.h g w.A (Program.S v w) =
      readTable (delta w.A v.h (Program.S v w)) (F v) := by
  rw [Y,pairing _ _ s (fun _ => F_support v)]

private theorem constant_mul (U : ℕ → ℤ) (a : ℤ) (p : ℤ[X]) :
    readTable U (C a * p) = a * readTable U p := by
  rw [pairing _ _ p.support (fun i hi => by rw [coeff_C_mul,notMem_support_iff.mp hi,mul_zero]),
    pairing U p p.support (fun i hi => notMem_support_iff.mp hi),mul_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul,mul_assoc]

private theorem shift_read (U : ℕ → ℤ) (a : ℤ) (p : ℤ[X]) :
    readTable U (p.comp (X+C a)) = readTable (mix a U) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add,map_add,hp,hq]
  | monomial n z =>
    rw [monomial_comp,constant_mul,pairing _ (monomial n z) {n}
        (fun i hi => by rw [coeff_monomial,ite_eq_right (by simpa [eq_comm] using hi)]),
        sum_singleton,coeff_monomial,ite_eq_left rfl,mix]
    rw [pairing U _ (range (n+1)) (by
      intro i hi
      rw [coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt (show n < i by simp only [mem_range] at hi; omega)]
      simp)]
    refine congrArg (z * ·) (sum_congr rfl fun i _ => ?_)
    rw [coeff_X_add_C_pow,mul_comm (a^(n-i))]

/-- The same translated polynomial can be read using either scalar
sequence. This proof does not use the program's terminal identity. -/
theorem weighted_Y :
    readTable (V v w) ((F v).comp (X+C (g*w.x))) - readTable (Program.S v w) (F v)
      = finalDelta v.m v.h g w.A (Program.S v w) := by
  have eq : mix (g*w.x) (V v w) = fun n => delta w.A v.h (Program.S v w) n + Program.S v w n := by
    unfold V
    rw [mix_part,funext (Program.C_eq v w),Program.L,mix_mix,
      show g*w.x + -(g*w.x + w.A) = -(w.A:ℤ) by ring]
    exact funext fun i => (delta_add _ _ _ i).symm
  rw [shift_read,eq,Y_table]
  have hf : ∀ i ∉ s, (F v).coeff i = 0 := fun _ => F_support v
  rw [pairing _ _ _ hf,pairing _ _ _ hf,pairing _ _ _ hf,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem boundary :
    finalDelta v.m v.h g w.A (Program.S v w) = Program.den v*w.x*w.y -
      (readTable (Program.S v w) (F v) - readTable (V v w) (F v) -
        w.x * readTable (V v w) (E v)) + w.x * readTable (V v w) (low v) := by
  have base : readTable (V v w) (C (g^R*w.x)) = Program.den v*w.x*w.y := by
    rw [pairing _ _ {0} (by intro i hi; rw [coeff_C,ite_eq_right (by simpa using hi)]),
      sum_singleton,coeff_C_zero,V_zero,Program.den_eq]
  rw [← weighted_Y,bit,map_add,map_add,map_add,base,constant_mul,constant_mul]
  ring

theorem delta_read :
    finalDelta v.m v.h g w.A (Program.S v w) =
      Program.den v*w.x*w.y - Program.gain v w + Program.B v w R := by
  rw [boundary,← G_table,← B_table]

end
end UniformDigits.FinalPolynomials

namespace UniformDigits.FinalAudit
open Finset OnePolynomial OneCompute Weight BinomialRow

private def sample (m h : ℕ) (Γ : ℤ) (w : Input) :=
  let R := r m h
  let S := fun n => if n = 0 then w.y else if n < R then (w.pick (n-1) : ℤ) else 0
  let D := mix (-(Γ*w.x+w.A)) S
  let V := part (w.A:ℤ) h D
  let W := weights m h
  let G := ∑ i ∈ Ico (K m h) (R+1), read W i * Γ^(R-i) *
    (S i + factor m h w.x i * V i)
  let Y := ∑ i ∈ Ico (K m h) (R+1), read W i * Γ^(R-i) * delta w.A h S i
  let B := w.x * ∑ i ∈ Ico 1 R,
    (if h=1 then choose R i / 2 else 0) * (2*Γ^(R-i)*D i)
  let u := (w.pick (R-1) : ℤ)
  let v := u - (G - Γ^R*w.x*w.y)
  (G,Y,B,u,v)

#guard weights 2 1 == [0,0,1]
#guard weights 2 2 == [0,0,0,10,-15,6]
#guard sample 2 2 2 ⟨true,true,1,[0,0,3,0,21]⟩ == (18,14,0,21,35)
-- The same shifted polynomial is used in both readings for the example at j = 2.
#guard sample 2 1 2 ⟨true,true,1,[4,13]⟩ == (15,-7,4,13,2)
#guard sample 2 1 2 ⟨true,true,1,[4,4]⟩ == (15,-7,4,4,-7)
#guard sample 2 1 2 ⟨true,true,1,[5,4]⟩ == (21,-9,8,4,-13)
#guard sample 2 1 2 ⟨false,true,1,[5,4]⟩ == (9,-9,0,4,-5)
#guard sample 2 1 2 ⟨true,true,0,[0,4]⟩ == (-4,0,-8,4,12)

#print axioms FinalPolynomials.V_zero
#print axioms FinalPolynomials.subtotal
#print axioms FinalPolynomials.Y_table
#print axioms FinalPolynomials.endpoints
#print axioms FinalPolynomials.bit
#print axioms FinalPolynomials.E_last
#print axioms FinalPolynomials.F_support
#print axioms FinalPolynomials.E_support
#print axioms FinalPolynomials.low_terms
#print axioms FinalPolynomials.gain
#print axioms FinalPolynomials.Y
#print axioms FinalPolynomials.low_read
#print axioms FinalPolynomials.delta_read
#print axioms FinalPolynomials.G_table
#print axioms FinalPolynomials.B_table
#print axioms FinalPolynomials.low_product
#print axioms FinalPolynomials.boundary
#print axioms FinalPolynomials.weighted_Y
#print axioms Program.gain_delta
#print axioms Budget.terminal_bound
#print axioms Budget.program_legal
#print axioms Program.program_read
#print axioms Read.terms

open Lean
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `OneNorm then throwError "OneNorm is still imported"
  for n in [`UniformDigits.OneNorm.b_bound,`UniformDigits.OneCompute.power,
      `UniformDigits.OneCompute.conv,`UniformDigits.OneCompute.inner,`UniformDigits.Weight.Program.gain_early,
      `UniformDigits.Weight.Program.modulus,`UniformDigits.Weight.Program.end_read] do
    if env.contains n then throwError "Retired declaration {n}"
  let common := [``Weight.Program.gain_delta, ``Weight.Program.weighted_row, ``Weight.Program.low_end,
    ``Weight.Program.gain_eq, ``OneCompute.weights_eq, ``OnePolynomial.b_formula, ``Flat.term_coeff,
    ``Weight.delta_add, ``Weight.scaled_delta, ``Weight.scaled_mix, ``Weight.translated,
    ``BinomialRow.part, ``BinomialRow.mix_part, ``BinomialRow.mix_mix, ``OnePolynomial.B_self]
  for (target,extra) in [
      (``Weight.Budget.program_legal, [``Weight.Budget.terminal_bound,``OnePolynomial.b_natural,
        ``Weight.Budget.delta_bound,``Weight.Budget.source_bound,``Weight.Budget.S_bound,
        ``Weight.Program.input_eq,``Weight.Program.split_eq]),
      (``Weight.Read.terms, [``Weight.Holds.residues,``Weight.Program.program_read,
        ``Weight.Program.coefficient,``Weight.Program.rowScale,``Weight.Read.preceding,
        ``Weight.Holds.end_sum,``Weight.Holds.final_right,``Weight.Holds.on_previous,
        ``Weight.Read.earlier_mod,``Weight.Read.contribution,``Weight.Read.row])] do
    let mut seen : NameSet := {}
    let mut todo := #[target]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "Missing {n}"
      for m in d.getUsedConstantsAsSet.toList do
        if m == `sorryAx || m == `RiemannHypothesis then throwError "Unexpected {m}"
        if (`UniformDigits).isPrefixOf m || m.toString.startsWith "_private.RH.Digits." then todo := todo.push m
    for n in common ++ extra do
      unless seen.contains n do throwError "{target} bypasses {n}"
    logInfo m!"{target} passes {(common ++ extra).length} dependency checks."
  let mut done : NameSet := {}
  let mut stack := #[``FinalPolynomials.delta_read]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if done.contains n then continue
    done := done.insert n
    let some d := env.find? n | throwError "missing {n}"
    for m in d.getUsedConstantsAsSet.toList do
      if (`UniformDigits).isPrefixOf m || m.toString.startsWith "_private.RH.Digits." then stack := stack.push m
  for n in [``FinalPolynomials.bit,``FinalPolynomials.weighted_Y,``FinalPolynomials.G_table,
      ``FinalPolynomials.B_table,``FinalPolynomials.Y_table,``BinomialRow.mix_part,``BinomialRow.mix_mix] do
    unless done.contains n do throwError "literal polynomial proof bypasses {n}"
  for n in [``Weight.Program.gain_delta,``Weight.late_delta] do
    if done.contains n then throwError "literal polynomial proof reuses {n}"
  logInfo "The literal polynomial calculation recovers the same terminal integer independently."
end UniformDigits.FinalAudit
