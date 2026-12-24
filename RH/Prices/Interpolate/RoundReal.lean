module
public import RH.Prices.Interpolate.FixedPower

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter Receipts
open scoped Classical Pointwise
namespace InsertRows
variable {K S T : Type} [Field K] (f : Bool → T → S)

/-- The old rational statement and its extension to arbitrary real weights. -/
def boundReal (t : Bool → ℝ) (p : Obj K S → ℝ) (x : Obj K T) : ℝ :=
  ∑ j, t j * p (Obj.map (f j) x)

def bound (t : Bool → ℚ) := boundReal (K:=K) f (fun j => (t j:ℝ))

namespace FixedPower

/-- A non-padding ticket is charged at the next grid point, so it has
positive price even when the exact price was zero. -/
def up (m : ℕ) (x : ℝ) : ℚ := (⌊(m:ℝ)*x⌋₊+1:ℕ) / (m:ℚ)

lemma up_bounds {m : ℕ} (hm : 0 < (m:ℝ)) (x : ℝ) (hx : 0 ≤ x) :
    1/(m:ℝ) ≤ (up m x:ℝ) ∧ x ≤ (up m x:ℝ) ∧ (up m x:ℝ) ≤ x+1/(m:ℝ) := by
  unfold up
  push_cast
  refine ⟨div_le_div_of_nonneg_right (by simp) hm.le,?_,?_⟩
  · rw [le_div_iff₀ hm,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne',mul_comm x]
  exact add_le_add_left (Nat.floor_le (mul_nonneg hm.le hx)) _

def weights (m : ℕ) (t : Bool → ℝ) (j : Bool) : ℚ :=
  let r := (⌊(m:ℝ)*t true⌋₊:ℚ) / m
  if j then r else 1-r

lemma weights_bounds {m : ℕ} (hm : 0 < (m:ℝ)) {t : Bool → ℝ}
    (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1) :
    (∀ j, 0 ≤ weights m t j) ∧ ∑ j, weights m t j = 1 ∧
      (weights m t true:ℝ) ≤ t true ∧ t true ≤ (weights m t true:ℝ) + 1/m := by
  have low : (weights m t true:ℝ) ≤ t true := by
    simp only [weights,ite_true,Rat.cast_div,Rat.cast_natCast]
    rw [div_le_iff₀ hm,mul_comm (t true)]
    exact Nat.floor_le (mul_nonneg hm.le (nn true))
  refine ⟨?_,by simp [weights],low,?_⟩
  · have u : (weights m t true:ℝ) ≤ 1 := low.trans
      ((Finset.single_le_sum (f:=t) (fun j _ => nn j) (Finset.mem_univ true)).trans_eq unit)
    intro j
    cases j
    · exact sub_nonneg.mpr (show weights m t true ≤ 1 by exact_mod_cast u)
    simp only [weights,ite_true]
    positivity
  simp only [weights,ite_true,Rat.cast_div,Rat.cast_natCast]
  rw [← add_div,le_div_iff₀ hm,mul_comm]
  exact (Nat.lt_floor_add_one _).le

/-- Each letter costs at most (1 + D)/m extra. Floor the second weight,
so only the first projected price needs the upper bound D here. -/
lemma round_rate {m : ℕ} (hm : 0 < (m:ℝ)) {t : Bool → ℝ}
    (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1)
    (p : Obj K S → ℝ) (y : Obj K T) {D : ℝ}
    (h0 : ∀ j, 0 ≤ p (Obj.map (f j) y)) (hD : p (Obj.map (f false) y) ≤ D) :
    (rate f (weights m t) (up m ∘ p) y : ℝ) ≤ boundReal f t p y + (1+D)/(m:ℝ) := by
  let r := weights m t
  obtain ⟨pos,sum,le,ge⟩ := weights_bounds hm nn unit
  have sr : ∑ j, (r j:ℝ) = 1 := by exact_mod_cast sum
  have a : (rate f r (up m ∘ p) y:ℝ) ≤ bound f r p y + 1/m := by
    rw [rate,Rat.cast_sum]
    calc
      _ ≤ ∑ j, (r j:ℝ)*(p (Obj.map (f j) y)+1/m) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Rat.cast_mul]
        exact mul_le_mul_of_nonneg_left (up_bounds hm _ (h0 j)).2.2 (by exact_mod_cast pos j)
      _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sr,one_mul];rfl
  refine a.trans ?_
  have b := mul_le_mul (show t true-(r true:ℝ) ≤ 1/m by linarith only [ge])
    hD (h0 false) (by positivity)
  have c := mul_nonneg (sub_nonneg.mpr le) (h0 true)
  change 0 ≤ (t true-(r true:ℝ))*p (Obj.map (f true) y) at c
  simp only [Fintype.sum_bool] at sr unit
  simp only [bound,boundReal,Fintype.sum_bool,div_eq_mul_inv] at b ⊢
  linarith only [b,c,congrArg (fun w => w * p (Obj.map (f false) y)) sr,
    congrArg (fun w => w * p (Obj.map (f false) y)) unit]

end FixedPower
end InsertRows
end
