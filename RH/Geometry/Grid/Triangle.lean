module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Blend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
public import RH.Prices.Local.ApproxChart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Log
open OAI.NumberTheory.Transcendence Tensor WireGeometry Set
namespace GridApprox
@[expose] public noncomputable section

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

lemma pair_sq (X Y : Plane) :
    dist X Y^2 = (X 0 - Y 0)^2 + (X 1 - Y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply,PiLp.sub_apply]

/-- The selected comparison triangle has vertices 0, (a,0), (-q,h).
The three entries of its inverse are nonnegative and bounded by 2g. -/
structure Coordinates (g : ℕ) (a q h : ℝ) : Prop where
  a0 : 0 < a
  q0 : 0 ≤ q
  h0 : 0 < h
  a1 : a ≤ 1
  q1 : q ≤ 1
  h1 : h ≤ 1
  left : 1/a ≤ (↑(2*g : ℕ):ℝ)
  middle : q/(a*h) ≤ (↑(2*g : ℕ):ℝ)
  right : 1/h ≤ (↑(2*g : ℕ):ℝ)

lemma triangle {g : ℕ} (gp : 0 < g) {a b c : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (gap : c + 1/(g:ℝ) ≤ a+b) (large : a^2+b^2 ≤ c^2) :
    ∃ q h : ℝ, Coordinates g a q h ∧ b^2 = q^2+h^2 ∧ c^2 = (a+q)^2+h^2 := by
  let r := 1/(g:ℝ)
  have rp : 0 < r := by unfold r; positivity
  have ac : a ≤ c := (sq_le_sq₀ ha.1 hc).mp (by linarith only [large,sq_nonneg b])
  have bc : b ≤ c := (sq_le_sq₀ hb.1 hc).mp (by linarith only [large,sq_nonneg a])
  change c + r ≤ _ at gap
  have ra : r ≤ a := by linarith
  have ap := rp.trans_le ra
  let q := (c^2-a^2-b^2)/(2*a)
  have q0 : 0 ≤ q := div_nonneg (by linarith only [large]) (by positivity)
  have eq : q*(2*a) = c^2-a^2-b^2 := div_mul_cancel₀ _ (by positivity)
  have slack : r*(a+b+c) ≤ 2*a*(b-q) := by
    linarith only [mul_le_mul_of_nonneg_left (show r ≤ a+b-c by linarith) (show 0 ≤ a+b+c by
      linarith only [ha.1,hb.1,hc]),eq]
  have rq : r ≤ b-q := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [slack,mul_le_mul_of_nonneg_left ac rp.le,mul_nonneg rp.le hb.1]
  let h := Real.sqrt (b^2-q^2)
  have qb : q ≤ b := by linarith
  have sq : h^2 = b^2-q^2 := Real.sq_sqrt (by
    linarith only [pow_le_pow_left₀ q0 qb 2])
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have rh : r ≤ h := by
    refine rq.trans ((sq_le_sq₀ (rp.le.trans rq) h0).mp ?_)
    linarith only [sq,mul_nonneg (rp.le.trans rq) q0]
  have h1 : h ≤ b := (sq_le_sq₀ h0 hb.1).mp (by linarith only [sq,sq_nonneg q])
  have qh : r*q ≤ 2*a*h := by
    have w : r*(b+q) ≤ 2*a*(b-q) := by
      linarith only [slack,mul_le_mul_of_nonneg_left (qb.trans bc) rp.le,mul_nonneg rp.le ha.1]
    have m := mul_le_mul_of_nonneg_right w (add_nonneg hb.1 q0)
    have t : r*q^2 ≤ 2*a*h^2 := by
      linarith only [m,mul_nonneg rp.le (sq_nonneg b),mul_nonneg (mul_nonneg rp.le hb.1) q0,
        congrArg (fun z => 2*a*z) sq]
    apply (sq_le_sq₀ (mul_nonneg rp.le q0) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left t rp.le,
      mul_le_mul_of_nonneg_right ra (mul_nonneg ha.1 (sq_nonneg h)),sq_nonneg (a*h)]
  have ph := rp.trans_le rh
  have inv {x : ℝ} (hx : r ≤ x) : 1/x ≤ (↑(2*g : ℕ):ℝ) := by
    have e := (div_le_iff₀ (show (0:ℝ) < g by positivity)).mp hx
    push_cast
    apply (div_le_iff₀ (rp.trans_le hx)).mpr
    linarith only [e]
  refine ⟨q,h,⟨ap,q0,ph,ha.2,qb.trans hb.2,h1.trans hb.2,inv ra,?_,inv rh⟩,?_,?_⟩
  · push_cast
    apply (div_le_iff₀ (mul_pos ap ph)).mpr
    have z := mul_le_mul_of_nonneg_left qh (Nat.cast_nonneg g)
    rw [← mul_assoc,show (g:ℝ)*r = 1 from mul_div_cancel₀ _ (by positivity)] at z
    linarith only [z]
  · linarith only [sq]
  · linarith only [sq,eq]

end
end GridApprox
