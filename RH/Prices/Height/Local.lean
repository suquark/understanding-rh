module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Scalars.RationalProduct
public import RH.Tensor.Cost.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! Keep a separate row for each finite place in the test. The global
price and the tensor are fixed before the finite set is chosen. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Arith NumberField

class Rows (K : Type) [Field K] where
  places : Finset (FinPlace K)
  rational : ∀ [CharZero K], PrimeBase K

/-- One complex readout, obtained from the unique rational coordinate. -/
def Rows.arch (F : Type) [Field F] [CharZero F] [Rows F] : F →+* ℂ :=
  let : PrimeBase F := Rows.rational
  let e := RingEquiv.ofBijective (algebraMap ℚ F) ⟨(algebraMap ℚ F).injective,PrimeBase.onto⟩
  (algebraMap ℚ ℂ).comp e.symm.toRingHom

abbrev Row (K : Type) [Field K] [Rows K] := ↥(Rows.places (K := K))
abbrev LocalIndex (K : Type) [Field K] [Rows K] := Row K ⊕ Unit

variable {K : Type} [Field K] [NumberField K]

theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..

theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- No common denominator and no rounding in the chosen finite place. -/
def RowBound (v : FinPlace K) (a : ℝ) (x : K) : Prop := v.abv x ≤ (2:ℝ)^a

namespace RowBound
variable {v : FinPlace K} {x y : K} {a b : ℝ}

lemma mono (hx : RowBound v a x) (h : a ≤ b) : RowBound v b x :=
  le_trans hx (two_mono h)

lemma zero : RowBound v a (0 : K) := by
  unfold RowBound
  rw [map_zero]
  positivity

lemma of_int (v : FinPlace K) (h : IsIntegral ℤ x) : RowBound v 0 x := by
  rw [RowBound, Real.rpow_zero]
  exact v.abv_le_one ⟨x,h⟩

lemma mul (hx : RowBound v a x) (hy : RowBound v b y) : RowBound v (a+b) (x*y) := by
  rw [RowBound, map_mul, two_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (by positivity)

lemma add (hx : RowBound v a x) (hy : RowBound v a y) : RowBound v a (x+y) :=
  (v.isNonarchimedean _ _).trans (max_le hx hy)

lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, RowBound v a (f i)) :
    RowBound v a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
end RowBound

variable [Rows K]

def mass (u : LocalIndex K → ℝ) : ℝ :=
  (∑ v : Row K, v.val.place.weight * u (.inl v)) + u (.inr ())

def total (K : Type) [Field K] [NumberField K] [Rows K] : ℝ :=
  (∑ v : Row K, v.val.place.weight) + 1

lemma total_pos : 0 < total K :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun v _ => v.val.place.weight_pos.le) zero_lt_one

def tax (u : LocalIndex K → ℝ) : ℝ := mass u / total K

theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  rw [tax, div_eq_iff total_pos.ne', mass, ← Finset.sum_mul, total]
  ring

theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  simp only [tax, mass, mul_add, Finset.sum_add_distrib]
  ring

theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  simp only [tax, mass, mul_left_comm _ c, ← Finset.mul_sum, ← mul_add, mul_div_assoc]

theorem tax_neg_iff (u : LocalIndex K → ℝ) : tax u < 0 ↔ mass u < 0 := by
  rw [tax, div_lt_iff₀ total_pos, zero_mul]

lemma row_product_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ‖Rows.arch K x‖ ≤ (2:ℝ) ^ (u (.inr ())))
    (hf : ∀ v : Row K, RowBound v.val (u (.inl v)) x) : x = 0 := by
  by_contra hx
  let : PrimeBase K := Rows.rational
  have lower := PrimeBase.retained Rows.places (Rows.arch K) x hi
  apply (mul_neg_of_neg_of_pos ((tax_neg_iff u).mp hu) (Real.log_pos (by norm_num : (1:ℝ)<2))).not_ge
  unfold mass
  rw [add_mul, Finset.sum_mul]
  refine lower.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) ?_)
  · rw [mul_assoc, ← Real.log_rpow (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (v.val.abv.pos hx) (hf v))
      v.val.place.weight_pos.le
  · rw [← Real.log_rpow (by norm_num : (0:ℝ)<2)]
    exact Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff _ (Rows.arch K).injective).mpr hx)) ha

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or finite place) bound. -/
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | .inl place => ∀ x, RowBound place.val a (v x)
  | .inr _ => ∑ x, ‖Rows.arch K (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2

namespace LocalBound

variable {t : LocalIndex K} {a b : ℝ} {v w : X → K}

theorem zero : LocalBound t (0 : X → K) a := by
  cases t with
  | inl place => exact fun x => RowBound.zero
  | inr => simp [LocalBound, sq_nonneg]

theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | inl place => exact fun x => (h x).mono e
  | inr =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)

theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | inl place => exact fun x => h _
  | inr =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h

theorem entry (h : LocalBound (Sum.inr ()) v a) (x) :
    ‖Rows.arch K (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖Rows.arch K (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)

theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | inl place => exact fun _ => (h _).mul (k _)
  | inr =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end LocalBound

/-- Integral throughout. -/
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)

omit [NumberField K] [Rows K] [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)

omit [NumberField K] [Rows K] in
lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))

omit [Fintype X] [Rows K] [NumberField K] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)

theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | inl place => exact fun _ => RowBound.of_int _ isIntegral_one
  | inr => simp [LocalBound]

theorem LocalBound.pow {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
