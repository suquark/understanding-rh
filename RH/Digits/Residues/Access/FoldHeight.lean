module
public import RH.Geometry.Reflection.Probes.Depth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-! Only the depth of the actual field element is dilated.
The row indeterminates are introduced after these dilations. -/
@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace Classical
namespace ArcCost.Axis

open Probes

def start (r g : PL) (ε : ℝ) := g ⊓ ((r - PL.const ε) ⊔ 0)

def lift (r g : PL) (ε : ℝ) : ℕ → PL
  | 0 => start r g ε
  | i+1 => start r g ε ⊔ ((2 : ℝ) • (lift r g ε i).preScale 2⁻¹)

variable {r g : PL} {ε : ℝ}

lemma lift_read {E : Type} (D : Depth 2 E) {x : E → ZMod 2} (h : D.Has (D.ι x) g)
    (r : PL) (ε : ℝ) (i : ℕ) : D.Has (D.ι x) (lift r g ε i) := by
  have start : D.Has (D.ι x) (lift r g ε 0) :=
    D.mono h (fun _ => min_le_left _ _)
  induction i with
  | zero => exact start
  | succ i ih =>
    have a := D.pow ih 1
    have bit : D.ι x ^ 2 = D.ι x := by
      rw [← map_pow]
      exact congrArg D.ι (funext fun e => ZMod.pow_card (x e))
    rw [pow_one,bit,pow_one,Nat.cast_ofNat] at a
    exact D.sup start a

lemma lift_nn (hg : ∀ P, 0 ≤ g P) (i : ℕ) (P : Plane) :
    0 ≤ lift r g ε i P := by
  have base : 0 ≤ lift r g ε 0 P := le_min (hg P) (le_max_right ..)
  cases i
  · exact base
  exact le_max_of_le_left base

lemma lift_loss (he : 0 < ε) (i : ℕ) (P : Plane) :
    max (r P - lift r g ε i P) 0 ≤ max (r P - g P) 0 + ε := by
  have l : min (g P) (max (r P-ε) 0) ≤ lift r g ε i P := by
    cases i
    · exact le_of_eq rfl
    exact le_max_left ..
  refine max_le ?_ (by linarith only [he,le_max_right (r P - g P) 0])
  have h : r P - (max (r P - g P) 0 + ε) ≤ min (g P) (max (r P-ε) 0) := by
    apply le_min
    · linarith only [he,le_max_left (r P-g P) 0]
    · exact le_max_of_le_left (by linarith only [le_max_right (r P-g P) 0])
  linarith only [l,h]

lemma exact_range (hr : r.Homog) (hg : ∀ P, 0 ≤ g P)
    (i : ℕ) (P : Plane) (small : r P ≤ 2^i * ε) :
    lift r g ε (i+1) ((2:ℝ) • P) = lift r g ε i ((2:ℝ) • P) := by
  induction i generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at small
    change max (start r g ε ((2:ℝ) • P)) (2 * lift r g ε 0 ((2:ℝ)⁻¹ • (2:ℝ) • P)) = _
    rw [inv_smul_smul₀ (by norm_num)]
    have z : lift r g ε 0 P = 0 := by
      change min (g P) (max (r P-ε) 0) = 0
      rw [max_eq_right (sub_nonpos.mpr small),min_eq_right (hg P)]
    rw [z,mul_zero]
    exact max_eq_left (lift_nn (r:=r) (ε:=ε) hg 0 _)
  | succ i ih =>
    have e := ih ((2:ℝ)⁻¹ • P) (by
      rw [hr _ (by norm_num), inv_mul_le_iff₀ (by norm_num)]
      rw [pow_succ] at small
      linarith only [small])
    rw [smul_inv_smul₀ (by norm_num)] at e
    change max (start r g ε ((2:ℝ) • P)) (2*lift r g ε (i+1) ((2:ℝ)⁻¹ • (2:ℝ) • P)) =
      max (start r g ε ((2:ℝ) • P)) (2*lift r g ε i ((2:ℝ)⁻¹ • (2:ℝ) • P))
    rw [inv_smul_smul₀ (by norm_num),e]

lemma halve (hr : r.Homog) (hg : ∀ P, 0 ≤ g P)
    (i : ℕ) (P : Plane) (small : r P ≤ 2^i * ε) :
    (2:ℝ)⁻¹ * max (r ((2:ℝ) • P) - lift r g ε i ((2:ℝ) • P)) 0 ≤
       max (r P - lift r g ε i P) 0 := by
  have le : 2 * lift r g ε i P ≤ lift r g ε i ((2:ℝ) • P) := by
    rw [← exact_range hr hg i P small]
    change _ ≤ max (start r g ε ((2:ℝ) • P)) (2 * lift r g ε i ((2:ℝ)⁻¹ • (2:ℝ) • P))
    rw [inv_smul_smul₀ (by norm_num)]
    exact le_max_right ..
  rw [hr _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2⁻¹),mul_zero]
  exact max_le_max (by linarith only [le]) le_rfl

end ArcCost.Axis
end
