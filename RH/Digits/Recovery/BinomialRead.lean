module
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Lucas

/-! A rational polynomial with integer values. Reduction is applied to the values. -/
@[expose] public noncomputable section
namespace UniformDigits.BinomialRead
open Polynomial Finset

def poly (k : ℕ) : Polynomial ℚ := Ring.choose X k

def digit (z : ℤ) (j : ℕ) : ℤ := Ring.choose z (2^j)

lemma poly_degree (k : ℕ) : (poly k).natDegree ≤ k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    have h := Ring.choose_smul_choose (X : Polynomial ℚ) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, show k.succ-k=1 by omega,Ring.choose_one_right] at h
    unfold poly at *
    rw [← Polynomial.natDegree_smul _ k.succ_ne_zero, h]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    rw [← Polynomial.C_eq_natCast, Polynomial.natDegree_X_sub_C]

lemma poly_zero {k : ℕ} (hk : 0 < k) : (poly k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,poly]
  change evalRingHom 0 (Ring.choose X k : Polynomial ℚ) = 0
  rw [Ring.map_choose]
  simpa using Ring.choose_zero_pos ℚ hk

lemma eval_poly (k : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] (U : R) :
    aeval U (poly k) = Ring.choose U k := by
  rw [poly,Ring.map_choose,aeval_X]

lemma split (z : ℤ) (k : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] (U : R) :
    aeval ((z:R)+U) (poly k) -
      ∑ i ∈ Finset.Icc 1 k, ((Ring.choose z (k-i) : ℤ):R) * aeval U (poly i) =
        ((Ring.choose z k : ℤ):R) := by
  let : Module ℚ≥0 R := Module.compHom R (NNRat.castHom ℚ)
  have h (a : ℕ) : ((Ring.choose z a : ℤ):R) = Ring.choose (z:R) a :=
    Ring.map_choose (Int.castRingHom R) _ _
  simp only [eval_poly,h]
  rw [add_comm (z:R),Ring.add_choose_eq k (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose U i * Ring.choose (z:R) j),
    ← Nat.Ico_zero_eq_range,sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  have he : Ico (0+1) k.succ = Icc 1 k := by ext; simp
  rw [he,Ring.choose_zero_right,one_mul,Nat.sub_zero]
  have eq : ∑ i ∈ Icc 1 k, Ring.choose U i * Ring.choose (z:R) (k-i) =
      ∑ i ∈ Icc 1 k, Ring.choose (z:R) (k-i) * Ring.choose U i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq,add_sub_cancel_right]

lemma lucas (n j : ℕ) :
    (n.choose (2^j) : ZMod 2) = ((n / 2^j : ℕ) : ZMod 2) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=2^(j+1)) (p:=2)
    rw [← ZMod.intCast_eq_intCast_iff] at h
    rw [pow_succ',Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<2),
        Nat.choose_zero_right,Nat.cast_one,one_mul] at h
    push_cast at h
    rw [pow_succ',h,ih,Nat.div_div_eq_div_mul]

lemma digit_mod (z : ℤ) (j : ℕ) :
    (digit z j : ZMod 2) = ((z / 2^j % 2 : ℤ) : ZMod 2) := by
  rw [digit,show (2:ℤ)=((2:ℕ):ℤ) from rfl,ZMod.intCast_mod]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Ring.choose_natCast,Int.cast_natCast,lucas,←Nat.cast_pow,
        ← Int.natCast_ediv,Int.cast_natCast]
  | negSucc n =>
    rw [Int.negSucc_ediv _ (by positivity),Int.negSucc_eq, Ring.choose_neg]
    rw [show ((n:ℤ)+1+(2^j:ℕ)-1) = ((n+2^j:ℕ):ℤ) by push_cast; ring,
      Ring.choose_natCast,Int.cast_neg,ZMod.neg_eq_self_mod_two,←Nat.cast_pow]
    change _ = (((n:ℤ) / ((2^j:ℕ):ℤ)+1:ℤ):ZMod 2)
    rw [←Int.natCast_ediv]
    rcases Int.units_eq_one_or (Int.negOnePow (2^j:ℕ)) with e|e <;>
      rw [e] <;>
      simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul,Int.cast_add,Int.cast_one,Int.cast_neg,Int.cast_natCast,
        ZMod.neg_eq_self_mod_two,lucas,Nat.add_div_right _ (by positivity : 0<(2:ℕ)^j),
        Nat.cast_add,Nat.cast_one]

end UniformDigits.BinomialRead
