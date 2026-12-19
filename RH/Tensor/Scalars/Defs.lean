module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.RatIntegerLine

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Data.Int.WithZero
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Finite.Basic

/-! On the image of ℚ a finite place is a prime. A scalar written as a/b
has reading p^(ord_p b - ord_p a), with reading zero assigned to the zero scalar. -/

@[expose] public noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith

theorem integer_coordinates {K : Type*} [Field K] [CharZero K] (e : ℚ ≃+* K) :
    Function.Surjective (Int.castRingHom (𝓞 K)) := by
  intro z
  let w := RingOfIntegers.mapRingHom e.symm.toRingHom z
  obtain ⟨m,hm⟩ := Rat.integerIndex.symm.surjective w
  have h : (m:𝓞 ℚ) = w := by
    rw [← hm]
    simpa only [Int.cast_id] using (map_intCast Rat.integerIndex.symm m).symm
  refine ⟨m,?_⟩
  have d := congrArg (RingOfIntegers.mapRingHom e.toRingHom) h
  rw [map_intCast] at d
  refine d.trans ?_
  apply Subtype.ext
  exact e.apply_symm_apply _

variable (K : Type*) [Field K]

/-- The second field states a restriction on the base, without adding data to the prime. -/
structure FinPlace where
  prime : Nat.Primes
  rational : ∀ x : K, ∃ q : ℚ, (q : K) = x

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L]

namespace FinPlace

def resPrime [NumberField K] (u : FinPlace K) : Nat.Primes := u.prime

variable [NumberField K] [NumberField L] (v : FinPlace K)

theorem ext_prime {v w : FinPlace K} (h : v.resPrime.val = w.resPrime.val) : v = w := by
  cases v
  cases w
  cases Subtype.ext h
  rfl

abbrev place : Place K := .fin v
def e (_ : FinPlace K) : ℕ := 1
def f (_ : FinPlace K) : ℕ := 1
def deg : ℕ := v.e * v.f
def residueSize : ℕ := v.resPrime.val

omit [NumberField K] in
lemma e_pos : 0 < v.e := Nat.one_pos
omit [NumberField K] in
lemma f_pos : 0 < v.f := Nat.one_pos
omit [NumberField K] in
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
lemma card_eq : v.residueSize = v.resPrime.val ^ v.f := (pow_one _).symm

open WithZero
open scoped NNReal

def step : ℝ := v.resPrime.val
lemma one_lt_step : 1 < v.step := by unfold step; exact_mod_cast v.resPrime.property.one_lt
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val := pow_one _

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

def decode : K ≃+* ℚ :=
  (RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective, by
    simpa only [Function.Surjective,eq_ratCast] using v.rational⟩).symm

def reading : Valuation K ℤᵐ⁰ :=
  letI : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  (Rat.padicValuation v.resPrime.val).comap v.decode.toRingHom

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.valToReal (v.reading x)) := by
  intro x y
  exact (v.valToReal_strictMono.monotone ((v.reading).map_add x y)).trans_eq
    (v.valToReal_strictMono.monotone.map_max)

/-- Give an element of depth n the absolute value p^(-n). -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.valToReal (v.reading x)
  map_mul' x y := by simp only [valToReal,map_mul,NNReal.coe_mul]
  nonneg' x := v.valToReal_nonneg _
  eq_zero' x := by
    rw [← v.valToReal_zero,v.valToReal_strictMono.injective.eq_iff,Valuation.zero_iff]
  add_le' x y := (v.isNonarchimedean' x y).trans
    (max_le_add_of_nonneg (v.valToReal_nonneg _) (v.valToReal_nonneg _))

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.reading x) := rfl

end FinPlace

variable [NumberField K] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

omit [NumberField K] in
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place
end OAI.NumberTheory.Transcendence.Arith
