import RH.Tensor.Blocks.FusionNormalize
import RH.Tensor.Blocks.FusionCoefficient
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Wilson

/-!
One block consists of p applications of f ↦ f' + (1+X^(p-1))f.
On the multiples of p in the degree variable there are two extreme
moves.  A drop by p uses every derivative.  Modulo p an unscaled block
simply adds p(p-1) to the degree.  These two facts determine all
nonzero boundary transitions after the integral scaling.
-/
noncomputable section
open Polynomial Finset FiniteBlocks CyclotomicDigits Fusion.Scaled
namespace SplitCoefficient

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
/-- To lower the degree by r in r steps, all r operations must be derivatives. -/
lemma lowest (i r : ℕ) :
    ((nabla p (1:ℤ) 1)^[r] (X^(i+r))).coeff i =
      ∏ t ∈ range r, (((i+t+1:ℕ)):ℤ) := by
  induction r generalizing i with
  | zero => simp [coeff_X_pow]
  | succ r ih =>
    have v (j : ℕ) (hj : j ≤ i) :=
      low_vanish p (1:ℤ) 1 r (i+(r+1)) j (by omega)
    rw [Function.iterate_succ_apply',nabla,add_mul,mul_assoc,coeff_add,coeff_add,
      coeff_derivative,coeff_C_mul,coeff_C_mul,mul_comm (X^_),coeff_mul_X_pow',
      v i le_rfl, v (i-(p-1)) (by omega),
      show i+(r+1)=i+1+r by omega,ih,prod_range_succ']
    simp only [ite_self,mul_zero,add_zero,Nat.cast_add,Nat.cast_one]
    apply congrArg (· * ((i:ℤ)+1))
    exact prod_congr rfl fun j _ => by ring

/-- The extreme downward step, after the mandatory factor of p is removed. -/
lemma down (b l : ℕ) :
    (step p 1 1 b (p*l+p) (p*l) : ZMod p) =
      (∏ t ∈ range (p-1), ((t+1:ℕ) : ZMod p)) * ((l+1:ℕ):ZMod p) := by
  have levels : level p b (p*l+p) = level p (b+1) (p*l) := by
    unfold level
    rw [Nat.succ_mul]
    congr 1
    omega
  have h : block p (1:ℤ) 1 (p*l+p) (p*l) =
      (∏ t ∈ range (p-1), ((p*l+t+1:ℕ):ℤ)) * (l+1:ℕ) * (p:ℤ) := by
    rw [block,lowest]
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hp.out.pos]
    rw [prod_range_succ, Nat.add_assoc (p*l) (p-1) 1,Nat.sub_add_cancel hp.out.pos]
    push_cast
    ring
  rw [step,adjust,ite_eq_left levels,h,Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_natCast]
  simp only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero (ZMod p) p,zero_mul,zero_add]

/-- The transfer at the first level over p-1 is zero. -/
lemma stop (b : ℕ) :
    (step p 1 1 b (p*(p-1)+p) (p*(p-1)) : ZMod p) = 0 := by
  rw [down, Nat.sub_add_cancel hp.out.pos, CharP.cast_eq_zero (ZMod p) p,mul_zero]

lemma up (b : ℕ) :
    (step p 1 1 b 0 (p*(p-1)) : ZMod p) = 1 := by
  have changeLevel : level p (b+1) (p*(p-1)) = level p b 0 + 1 := by
    unfold level
    rw [← Nat.add_div_right _ (pow_pos hp.out.pos 2)]
    have e : p+p*(p-1)=p^2 := by
      rw [Nat.mul_sub,Nat.mul_one,sq]; have := Nat.le_mul_of_pos_left p hp.out.pos;omega
    rw [Nat.succ_mul, Nat.add_assoc, e, Nat.add_zero]
  rw [step,adjust,changeLevel,ite_eq_right (by omega),show level p b 0+1-level p b 0-1=0 by omega,
      pow_zero,one_mul]
  let φ := Int.castRingHom (ZMod p)
  change φ (block p 1 1 0 (p*(p-1))) = 1
  rw [block, ← coeff_map,with_map,Polynomial.map_pow,Polynomial.map_X,map_one,
    nabla_block p 0 (1:ZMod p) 1 (by simp)]
  simp [coeff_X_pow]

/-- At a point on the boundary, any strictly smaller source degree has
a strictly smaller level.  Thus the scaling cannot divide its entry by p. -/
lemma interior (b l j : ℕ) (edge : p ∣ b+1+l)
    (hj : j < p*l+p) (lo : p*l < j + p*(p-1)) :
    (step p 1 1 b j (p*l) : ZMod p) = 0 := by
  have changeLevel : level p b j < level p (b+1) (p*l) := by
    unfold level
    have div : p^2 ∣ (b+1)*p+p*l := by
      obtain ⟨k,hk⟩ := edge
      refine ⟨k,?_⟩
      calc
        _ = p*(b+1+l) := by ring
        _ = _ := by rw [hk]; ring
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos 2)).mpr
    rw [Nat.div_mul_cancel div,Nat.succ_mul]
    omega
  rw [step,adjust,ite_eq_right changeLevel.ne,Int.cast_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (block_cost p 1 1 (by simp) j _ lo),mul_zero]

end SplitCoefficient
end

/-!
The boundary condition b+l ≡ 0 modulo p relates the number b of
completed blocks to the degree p*l. Multiplication by l! makes
the surviving transition a change of sign in both cases.
-/
noncomputable section
open Polynomial Finset FiniteBlocks CyclotomicDigits Fusion.Scaled
namespace SplitCoefficient
variable (p : ℕ) [hp : Fact p.Prime]

lemma drop (b l : ℕ) (edge : p ∣ b+1+l) (lt : l+1 < p) :
    (state p 1 1 (b+1) (p*l) : ZMod p) =
      -1 * ((l+1:ℕ):ZMod p) * (state p 1 1 b (p*(l+1)) : ZMod p) := by
  have h : (∏ t ∈ range (p-1), ((t+1:ℕ):ZMod p)) = -1 := by
    simpa only [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod] using ZMod.wilsons_lemma p
  rw [state,Int.cast_sum,sum_eq_single_of_mem (p*l+p) (mem_range.mpr (by omega))]
  · rw [Int.cast_mul,down,h,Nat.mul_succ]
  · intro j hj hne
    have lo := Nat.mul_lt_mul_of_pos_left (show l < p-1 by omega) hp.out.pos
    rw [Int.cast_mul,interior p b l j edge (by have := mem_range.mp hj;omega) (by omega),
      zero_mul]

lemma rise (b : ℕ) (edge : p ∣ b+1+(p-1)) :
    (state p 1 1 (b+1) (p*(p-1)) : ZMod p) = (state p 1 1 b 0 : ZMod p) := by
  rw [state,Int.cast_sum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Int.cast_mul,up,one_mul]
  · intro j hj hne
    rw [Int.cast_mul]
    by_cases eq : j = p*(p-1)+p
    · rw [eq,stop,zero_mul]
    · rw [interior p b (p-1) j edge (by have := mem_range.mp hj;omega) (by omega),zero_mul]

theorem boundary (b l : ℕ) (lt : l < p) (edge : p ∣ b+l) :
    (state p 1 1 b (p*l) : ZMod p) * (l.factorial:ZMod p) = (-1)^b := by
  induction b generalizing l with
  | zero =>
    rw [Nat.zero_add] at edge
    rw [Nat.eq_zero_of_dvd_of_lt edge lt]
    simp [state]
  | succ b ih =>
    by_cases endrow : l = p-1
    · subst l
      have hb : p ∣ b := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hp.out.pos] at edge
        exact (Nat.dvd_add_left (dvd_refl _)).mp edge
      have val := ih 0 hp.out.pos (by simpa)
      simp only [Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at val
      rw [rise p b edge,ZMod.wilsons_lemma,val,pow_succ]
    · have hl : l+1 < p := by omega
      have val := ih (l+1) hl (by rwa [show b+(l+1) = b+1+l by omega])
      rw [Nat.factorial_succ,Nat.cast_mul] at val
      rw [drop p b l edge hl,pow_succ,←val]
      ring

/-- The integer quotient has residue (-1)^k, also for p=2 and k=0. -/
theorem residue (k : ℕ) :
    (quotient p 1 1 (k*p^2) : ZMod p) = (-1)^k := by
  have val := boundary p (k*p) 0 hp.out.pos (by simp)
  simp only [Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at val
  rw [Nat.mul_comm k p,pow_mul,ZMod.pow_card] at val
  rw [quotient,Fusion.Scaled.read]
  have form : k*p^2 = p*k*p := by ring
  rw [form,Nat.mul_mod_left, Nat.mul_div_cancel _ hp.out.pos]
  simpa [coeff_X_pow] using val


/-- With positive input weights, every integer coefficient is positive.
This matters because padicValInt uses the value zero at the integer zero. -/
lemma positive (n : ℕ) : 0 < Fusion.Window.value p (1:ℤ) 1 n := by
  rw [Fusion.Window.correct p 1 1 hp.out.pos]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Fusion.Window.next]
      exact add_pos_of_pos_of_nonneg (mul_pos one_pos (ih n (by omega)))
        (mul_nonneg (by positivity) (ih _ (by omega)).le)

theorem lower_integer (n : ℕ) :
    n/p - n/p^2 ≤ padicValInt p (Fusion.Window.value p 1 1 n) := by
  refine ((padicValInt_dvd_iff _ _).mp ?_).resolve_left (positive p n).ne'
  exact ⟨quotient p 1 1 n, exact_factor p 1 1 (by simp) n⟩

theorem exact_integer (k : ℕ) :
    padicValInt p (Fusion.Window.value p 1 1 (k*p^2)) = k*(p-1) := by
  have h : ¬ (p:ℤ) ∣ quotient p 1 1 (k*p^2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,residue]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have qne : quotient p 1 1 (k*p^2) ≠ 0 := fun eq => h (eq ▸ dvd_zero _)
  have expo : (k*p^2)/p - (k*p^2)/p^2 = k*(p-1) := by
    rw [Nat.mul_div_cancel _ (pow_pos hp.out.pos 2),sq,← Nat.mul_assoc,
      Nat.mul_div_cancel _ hp.out.pos,Nat.mul_sub,Nat.mul_one]
  rw [exact_factor p 1 1 (by simp),expo,
    padicValInt.mul (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)) qne,
    padicValInt.eq_zero_of_not_dvd h,add_zero,← Int.natCast_pow,padicValInt.of_nat,
    padicValNat.pow,padicValNat_self,mul_one]

/-- n! times the coefficient of T^n in exp(T + T^p / p). -/
def number (p n : ℕ) : ℚ :=
  (n.factorial:ℚ) *
    PowerSeries.coeff n (PowerSeries.subst
      ((PowerSeries.X:PowerSeries ℚ) + (p:ℚ)⁻¹ • PowerSeries.X^p) (PowerSeries.exp ℚ))

lemma number_eq (n : ℕ) :
    number p n = ((Fusion.Window.value p (1:ℤ) 1 n : ℤ) : ℚ) := by
  have h := Fusion.scaled_coefficient p (1:ℚ) n
  rw [one_smul,one_pow,mul_one,one_pow,mul_one] at h
  rw [number,h,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

theorem lower (n : ℕ) :
    ((n/p - n/p^2 : ℕ) : ℤ) ≤ padicValRat p (number p n) := by
  rw [number_eq,padicValRat.of_int]
  exact_mod_cast lower_integer p n

theorem exact_multiple (k : ℕ) :
    padicValRat p (number p (k*p^2)) = ((k*(p-1):ℕ):ℤ) := by
  rw [number_eq,padicValRat.of_int,exact_integer]

end SplitCoefficient
end

open PowerSeries
open SplitCoefficient

example (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicValRat p (((k*p^2).factorial:ℚ) *
      coeff (k*p^2) (subst ((X:PowerSeries ℚ) + (p:ℚ)⁻¹ • X^p) (exp ℚ))) =
      (k:ℤ)*(p-1:ℤ) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  simpa only [number,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one] using exact_multiple p k

example (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n/p:ℕ):ℤ) - ((n/p^2:ℕ):ℤ) ≤
    padicValRat p ((n.factorial:ℚ) *
      coeff n (subst ((X:PowerSeries ℚ) + (p:ℚ)⁻¹ • X^p) (exp ℚ))) := by
  have hp : n/p^2 ≤ n/p := by
    rw [sq,← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  simpa only [number,Nat.cast_sub hp] using lower p n

example : Fusion.Window.value 2 (1:ℤ) 1 4 = 10 := by decide
example : Fusion.Window.value 3 (1:ℤ) 1 9 = 5769 := by decide
example : (5769:ℤ) = 3^2 * 641 ∧ (641:ℤ) % 3 = 2 := by decide

#print axioms SplitCoefficient.boundary
#print axioms SplitCoefficient.residue
#print axioms SplitCoefficient.positive
#print axioms SplitCoefficient.number_eq
#print axioms SplitCoefficient.lower
#print axioms SplitCoefficient.exact_multiple
#check SplitCoefficient.boundary
#check SplitCoefficient.residue
#check SplitCoefficient.lower
#check SplitCoefficient.exact_multiple
