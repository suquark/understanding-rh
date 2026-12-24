import RH.Digits.Increments.BinaryAccountAngle

/-! Reflection and dilation preserve the integral of the input
cost. Its reflected support is the strip 2 < s < 4, cut off below
by the available height of the original word. -/

noncomputable section
open ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace
namespace UniformDigits.BinaryAccount

def radius (T : ℝ) (P : Plane) := max |P 0| (|P 1| / T) / 2

def ringSet (T : ℝ) : Set Plane := radius T ⁻¹' Set.Icc 1 2

def base (X : PL) (P : Plane) := 2 * X ((2:ℝ)⁻¹ • P)

def refund (X : PL) (H : ℝ) (P : Plane) :=
  max (base X P - max (H * (-P 1)) 0) 0

structure Horizontal (X W : PL) (g H : ℝ) : Prop where
  gp : 0 < g
  tall : 1 ≤ H
  wall (P : Plane) : W P = max (H * P 1) 0
  cap (P : Plane) : X P ≤ g * max (P 0) 0
  support (P : Plane) : P 0 ≤ 1 ∨ 2 ≤ P 0 → X P = 0
  horizontal (P Q : Plane) : P 0 = Q 0 → X P = X Q

namespace Horizontal
variable {X W : PL} {g H : ℝ} (a : Horizontal X W g H)
include a

lemma wall_nn (P : Plane) : 0 ≤ W P := by
  rw [a.wall]
  exact le_max_right ..

lemma base_cap (P : Plane) : base X P ≤ g * max (P 0) 0 := by
  have j := mul_le_mul_of_nonneg_left (a.cap ((2:ℝ)⁻¹ • P)) (by norm_num : (0:ℝ) ≤ 2)
  rw [PiLp.smul_apply, smul_eq_mul, ← mul_zero (2:ℝ)⁻¹, ← mul_max_of_nonneg _ _
    (by norm_num : (0:ℝ) ≤ 2⁻¹)] at j
  exact j.trans_eq (by ring)

omit a in
lemma refund_le (P : Plane) : refund X H P ≤ max (base X P) 0 :=
  max_le_max (sub_le_self _ (le_max_right ..)) le_rfl

lemma match_cost : ∃ K, Pairing (fun P => max (X P - W P) 0) (refund X H) K (2*g) 2 := by
  let f := (X-W) ⊔ 0
  have gp := a.gp
  refine Pairing.of_pl f (by norm_num) (by positivity) ?_ (fun _ => le_max_right ..)
    ?_ (fun x => 2*Real.pi-x) (fun h => h.reverse) ?_
  · intro P h
    have hx := a.support P (.inl ((le_abs_self _).trans ((PiLp.norm_apply_le P 0).trans h)))
    change max (X P - W P) 0 = 0
    rw [hx, max_eq_right (sub_nonpos.mpr (a.wall_nn P))]
  · intro P
    apply max_le _ (by positivity)
    refine (sub_le_self _ (a.wall_nn P)).trans ?_
    rcases le_total 2 (P 0) with h|h
    · rw [a.support P (.inr h)]; positivity
    exact (a.cap P).trans ((mul_le_mul_of_nonneg_left (max_le h (by norm_num)) gp.le).trans_eq
      (mul_comm ..))
  · intro r x
    let Q := point (r/2) (2*Real.pi-x)
    let P := point r x
    have s : ((2:ℝ)⁻¹ • P) 0 = Q 0 := by simp [P,Q,point]; ring
    have t : Q 1 = -P 1 / 2 := by simp [P,Q,point]; ring
    change refund X H P = 2 * max (X Q - W Q) 0
    rw [refund,base,a.horizontal _ _ s, a.wall,t, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      mul_sub,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      show 2*(H*(-P 1/2)) = H*(-P 1) by ring,
      mul_zero]

end Horizontal

end UniformDigits.BinaryAccount
