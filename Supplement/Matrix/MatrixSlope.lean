module
public import Supplement.Matrix.MatrixMaps
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiation takes place only on the explicit logarithmic sum.
It does not compare solutions of finite tests at different rates. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open Real Finset
open scoped Classical
variable {I : Type} [Fintype I]

theorem det_abs [DecidableEq I] (A : Matrix I I ℤ) (s : I → ℕ)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A) :
    A.det.natAbs = ∏ i, s i := by
  have e : A.det.natAbs = (form s).det.natAbs := by
    apply Nat.dvd_antisymm
    · rw [←f,Matrix.det_mul,Matrix.det_mul,Int.natAbs_mul,Int.natAbs_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · rw [←g,Matrix.det_mul,Matrix.det_mul,Int.natAbs_mul,Int.natAbs_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rw [e,form,Matrix.det_diagonal,← Nat.cast_prod,Int.natAbs_natCast]

omit [Fintype I] in
theorem val_product (q : ℕ) (hq : q.Prime) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (t : Finset I) : padicValNat q (∏ i ∈ t, s i) = ∑ i ∈ t, padicValNat q (s i) := by
  let : Fact q.Prime := ⟨hq⟩
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t h ih =>
    rw [prod_insert h,sum_insert h,padicValNat.mul (hs a)
      (prod_ne_zero_iff.mpr (fun i _ => hs i)),ih]

theorem at_zero (q : ℕ) (s : I → ℕ) (D : ℝ) :
    phi q s 0 D = D * log (Fintype.card I) := by
  simp [phi,formula]

variable [Nonempty I]

theorem slope (q : ℕ) (s : I → ℕ) {D : ℝ} (hd : 0 < D) :
    HasDerivAt (fun t => phi q s t D)
      (-(log q) / Fintype.card I * (∑ i, (padicValNat q (s i):ℝ))) 0 := by
  let g (i : I) (t : ℝ) := exp (-(t * log q * padicValNat q (s i)) / D)
  have h (i : I) (_ : i ∈ univ) : HasDerivAt (g i)
      (-(log q * padicValNat q (s i)) / D) 0 := by
    simpa [g] using
      (((((hasDerivAt_id' (0:ℝ)).mul_const (log q)).mul_const
        (padicValNat q (s i):ℝ)).neg).div_const D).exp
  have value : (∑ i, g i 0) = Fintype.card I := by simp [g]
  have nz : (∑ i, g i 0) ≠ 0 := by rw [value]; positivity
  have hlog := ((HasDerivAt.fun_sum h).log nz).const_mul D
  rw [value,← sum_div,sum_neg_distrib,← Finset.mul_sum] at hlog
  convert hlog using 1
  · rfl
  have hn : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp

theorem slope_det [DecidableEq I] (q : ℕ) (hq : q.Prime)
    (A : Matrix I I ℤ) (s : I → ℕ) (hs : ∀ i, s i ≠ 0)
    (U V U' V' : Matrix I I ℤ) (f : U*A*V = form s) (g : U'*form s*V' = A)
    {D : ℝ} (hd : 0 < D) :
    HasDerivAt (fun t => phi q s t D)
      (-(log q) / Fintype.card I * padicValNat q A.det.natAbs) 0 := by
  rw [det_abs A s U V U' V' f g,val_product q hq s hs,Nat.cast_sum]
  exact slope q s hd

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
