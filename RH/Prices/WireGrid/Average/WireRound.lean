module
public import RH.Prices.Fractions.AffTests
public import RH.Prices.Transit.PayRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Every stated cost is positive and rational. Denominator clearing gives
a positive integer exponent in every column, including a loop. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace WireUpper
open FiniteStock Finset
variable {K I : Type} {J : Type*} [Field K] [Fintype J] {s : ℕ} {μ : ℚ}

def multiplier (z : J → ℚ) : ℕ := univ.lcm (fun j => (z j).den)

def multiple (r : ℕ) (z : ℚ) : ℕ := r / z.den * z.num.natAbs

lemma multiple_eq {r : ℕ} {z : ℚ} (h : 0 < z) (hd : z.den ∣ r) :
    (multiple r z:ℚ) = r*z := by
  rw [multiple,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,← Rat.den_mul_eq_num,
    abs_of_pos (mul_pos (by exact_mod_cast z.den_pos) h),← mul_assoc,
    ← Nat.cast_mul,Nat.div_mul_cancel hd]

def cleared (z : J → ℚ) (j : J) : ℕ := multiple (multiplier z) (z j)

lemma multiplier_pos (z : J → ℚ) : 0 < multiplier z :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)

lemma cleared_eq {z : J → ℚ} {j : J} (h : 0 < z j) :
    (cleared z j:ℚ) = multiplier z * z j := by
  have div : (z j).den ∣ multiplier z := dvd_lcm (f:=fun i => (z i).den) (mem_univ j)
  exact multiple_eq h div

/-- Clear the denominators once. Every positive rational quote gives
an exact exponent. Equal tensors with different quotes remain allowed. -/
theorem exact_powers (hp : 0<μ) (X : J → Obj K I) (t : J → ℚ)
    (live : ∃ j, X j ≠ 0) (pos : ∀ j, 0 < t j) :
    ∃ r : ℕ, 0 < r ∧ ∃ V : Menu K I,
      (∀ j, X j ^ ⌈r*μ/t j⌉₊ ∈ V) ∧
      (∀ A : Rows K I, ∀ᶠ p in A.rows, (∀ j, p (X j) ≤ (t j:ℝ)) → pay p V ≤ ((r*μ:ℚ):ℝ)) := by
  let z := fun j => μ / t j
  let r := multiplier z
  let n := cleared z
  have quote (j : J) : r*μ/t j = (n j:ℚ) := by
    rw [mul_div_assoc]
    exact (cleared_eq (z:=z) (div_pos hp (pos j))).symm
  let V : Menu K I :=
    ⟨Set.range (fun j => X j ^ n j),Set.finite_range _,by
      obtain ⟨j,hj⟩ := live
      exact ⟨_,Set.mem_range_self j,pow_ne_zero _ hj⟩⟩
  refine ⟨r,multiplier_pos z,V,fun j => ?_,fun A => ?_⟩
  · rw [quote,Nat.ceil_natCast]
    exact Set.mem_range_self j
  filter_upwards [eventually_all.mpr fun j => A.laws.pow (X j) (n j)] with p all cap
  apply pay_le_iff.mpr
  rintro _ ⟨j,rfl⟩
  refine (all j).trans_le ((mul_le_mul_of_nonneg_left (cap j) (Nat.cast_nonneg (n j))).trans_eq ?_)
  exact_mod_cast ((div_eq_iff (pos j).ne').mp (quote j)).symm

end WireUpper
end
