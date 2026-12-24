module
public import RH.Prices.WireGrid.First.ShiftBudget
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite shift chart with a positive lower target and opposite endpoints.
Coincident points have one name. Slot and pair sums keep all repetitions. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Finset
open scoped Classical
namespace FiniteStock.Shifts
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Keep the two old error inequalities and round only the number
of positions. The resulting size is strictly less than twice the old one. -/
def roundIndex (k : ℕ) := 2 ^ Nat.clog 2 (k+1) - 1

theorem roundIndex_spec (k : ℕ) :
    k ≤ roundIndex k ∧ roundIndex k + 1 < 2*(k+1) ∧
      roundIndex k + 1 = 2 ^ Nat.clog 2 (k+1) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
  have eq : roundIndex k + 1 = 2 ^ Nat.clog 2 (k+1) :=
    Nat.sub_add_cancel ((Nat.succ_pos k).trans_le h)
  refine ⟨by omega,?_,eq⟩
  rw [eq]
  by_cases hl : 1 < k+1
  · have e := Nat.clog_pos (by decide : 1 < 2) hl
    have a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hl
    rw [← Nat.succ_pred_eq_of_pos e,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left a (by decide)
  rw [Nat.clog_of_right_le_one (by omega : k+1 ≤ 1),pow_zero]
  omega

theorem realize_diameter (X : ι → Plane) {lam η γ : ℚ} (hl : 0 < lam) (he : 0 < η)
    (hg : (γ:ℝ) < ∑ e : ι × ι, dist (X e.1) (X e.2)) :
    ∃ (n : ℕ) (I : Type) (_ : Fintype I) (R : Chart ι I n)
      (f : I → Plane) (z : Slots ι n → Plane),
      R.γ = γ ∧ (∀ j i x, f (R.site (j,x) i) = X x + z i + z j) ∧
      (∀ x y, dist (f x) (f y) + lam ≤ (R.wire x y : ℝ)) ∧
      (∀ e, (R.upper e : ℝ) ≤ dist (X e.1) (X e.2) + η) ∧
      0 < R.L ∧ (∀ e, f (R.left e) = -f (R.right e) ∧ 0 < ‖f (R.right e)‖) ∧
      (R.L:ℝ) + 1 < ∑ e, dist (f (R.left e)) (f (R.right e)) := by
  let d (e : ι × ι) := dist (X e.1) (X e.2)
  let k := span (Fintype.card (ι × ι)) (∑ e, d e) lam η γ
  let n := roundIndex k
  let t := (n:ℝ)+1
  have ht : 0 ≤ t := by unfold t; positivity
  have hn := span_bounds (Fintype.card (ι × ι)) (lam:=lam) he hg
  have bigger : (k:ℝ)+1 ≤ (n:ℝ)+1 :=
    add_le_add_left (Nat.cast_le.mpr (roundIndex_spec k).1) _
  have slack := hn.1.trans (mul_le_mul_of_nonneg_right bigger
    (half_pos (Rat.cast_pos.mpr he)).le)
  have room := hn.2.trans (mul_le_mul_of_nonneg_right bigger (sub_pos.mpr hg).le)
  let p (e : ι × ι) (ji : Slots ι n × Slots ι n) := landing X (ji.1,e.1) ji.2
  let B (e : ι × ι) := size (p e) (step X e) t
  let r (e : ι × ι) := ‖extension (step X e) (B e)‖
  let w (e : ι × ι) := pole (step X e) (B e) t
  let far (e : ι × ι) := dist (-(w e)) (w e)
  have eq (e : ι × ι) : far e = 2*r e + ((n:ℝ)+1)*d e := by
    dsimp only [far,w,r,d]
    rw [across,pole_norm _ _ _ ht,step_norm]
    unfold t
    ring
  have large (e : ι × ι) : 2 < far e := by
    have h : 2 < r e := (size_pos (p e) (step X e) t).trans_lt (extension_large _ _)
    linarith only [h,eq e,mul_nonneg ht (dist_nonneg (x:=X e.1) (y:=X e.2))]
  let pt : ((Place ι n × Slots ι n) ⊕ ((ι × ι) ⊕ (ι × ι))) → Plane :=
    Sum.elim (fun bi => landing X bi.1 bi.2) (Sum.elim (fun e => -(w e)) w)
  let I := ↥(Set.range pt)
  let inst : Fintype I := (Set.finite_range pt).fintype
  let f : I → Plane := Subtype.val
  let R : Chart ι I n := {
    site := fun b i => Set.rangeFactorization pt (.inl (b,i))
    left := fun e => Set.rangeFactorization pt (.inr (.inl e))
    right := fun e => Set.rangeFactorization pt (.inr (.inr e))
    wire := fun x y => charge lam (f x) (f y)
    arms := fun e => allowance lam (r e)
    upper := fun e => quote η ‖step X e‖
    L := target lam γ n r
    γ := γ
    pos := by
      intro x y
      exact Rat.cast_nonneg.mp ((add_nonneg dist_nonneg (Rat.cast_nonneg.mpr hl.le)).trans
        (charge_bounds lam (f x) (f y)).1)
    swap := by
      intro j i x
      exact Subtype.ext (swap_offset X j i x)
    meet := by
      intro e j hj i
      exact Subtype.ext (adjacent X e j hj i)
    stretch := by
      intro e j hj i
      change charge lam (landing X (cycle e j,e.1) i) (landing X (j,e.2) i) ≤ _
      rw [wrap X e j hj i]
      exact quote_stretch he slack _ _
    total := by
      intro e j hj i
      change charge lam (landing X (cycle e j,e.1) i) (-(w e)) +
        charge lam (landing X (j,e.2) i) (w e) ≤ allowance lam (r e)
      rw [wrap X e j hj i]
      exact allowance_bounds (arms (p e) (step X e) t (cycle e j,i))
    room := le_max_right _ _
    dyadic := ⟨_,(roundIndex_spec k).2.2⟩
  }
  refine ⟨n,I,inst,R,f,offset X,rfl,fun _ _ _ => rfl,
    fun x y => (charge_bounds lam (f x) (f y)).1,?_,?_,?_,budget d r far room eq large⟩
  · intro e
    rw [←step_norm]
    exact (quote_bounds he _).2
  · exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · intro e
    refine ⟨rfl,?_⟩
    change 0 < ‖w e‖
    have h := large e
    unfold far at h
    rw [across] at h
    linarith only [h]

end FiniteStock.Shifts
end
