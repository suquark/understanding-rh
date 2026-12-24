module
public import Supplement.Copy.Arms
public import RH.Geometry.Sharing.Polygon.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A line through the destination with normal d + t orth(d). Its two rays see the two signs of the transverse coordinate. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

variable {Ω : Type*} {μ : Filter Ω} {k E G : Type} [Field k] [Finite E] [Nonempty E]
    {J : Ice μ k} {V : View Plane E}

open Finset PlanarPrice


def normal (d : Plane) (t : ℝ) := d + t • orth d
def alongLine (d : Plane) (t : ℝ) := orth d - t • d
def crossing (d a : Plane) := (‖d‖^2 - ⟪a,d⟫) / ⟪a,orth d⟫

lemma side (d a : Plane) (t : ℝ) :
    ⟪d, normal d t⟫ ≤ ⟪a,normal d t⟫ ↔
    ‖d‖^2 ≤ ⟪a,d⟫ + t * ⟪a,orth d⟫ := by
  have o : ⟪d,orth d⟫ = 0 := by
    simp [PiLp.inner_apply,orth,Fin.sum_univ_two]; ring
  simp only [normal,inner_add_right,real_inner_smul_right,o,mul_zero,add_zero,
    real_inner_self_eq_norm_sq]

omit [Finite E] [Nonempty E] in
lemma contact {d a : Plane} {t : ℝ} {x : E → G} (hd : d ≠ 0)
    (ha : V.center.Holds a x) (u : ⟪d,normal d t⟫ ≤ ⟪a,normal d t⟫) :
    (0 ≤ ⟪a,orth d⟫ → onRay V.center d (alongLine d t) x) ∧
    (⟪a,orth d⟫ ≤ 0 → onRay V.center d (-alongLine d t) x) := by
  let h := ⟪a,d⟫ + t * ⟪a,orth d⟫
  have h0 : 0 < ‖d‖^2 := by positivity
  have hh : ‖d‖^2 ≤ h := (side d a t).mp u
  have h1 := h0.trans_le hh
  have hc : 0 ≤ 1 - ‖d‖^2/h := sub_nonneg.mpr ((div_le_iff₀ h1).mpr (by rwa [one_mul]))
  have m := ha.segment (V.holds_zero x) (div_pos h0 h1).le hc (by ring)
  rw [smul_zero,add_zero] at m
  have eq : point d (alongLine d t) (⟪a,orth d⟫/h) = (‖d‖^2/h) • a := by
    apply ext_inner_right ℝ
    intro g
    rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        alongLine,inner_sub_left,real_inner_smul_left]
    have e := projection a g d
    field_simp
    unfold h
    linarith only [e]
  rw [←eq] at m
  exact ⟨fun s => ⟨_,div_nonneg s h1.le,m⟩,fun s =>
    ⟨-(⟪a,orth d⟫/h),neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg s h1.le),
      by simpa only [point,neg_smul,smul_neg,neg_neg] using m⟩⟩

/-- Between successive crossings every eligible site at an interior
direction is eligible all the way to both endpoints. -/
lemma unchanged {l t r : ℝ} {S : Finset ℝ}
    (left : l < t) (right : t < r)
    (none : ∀ c ∈ S, l < c → r ≤ c)
    {d a : Plane} (mem : crossing d a ∈ S)
    (u : ⟪d,normal d t⟫ ≤ ⟪a,normal d t⟫) :
    ⟪d,normal d l⟫ ≤ ⟪a,normal d l⟫ ∧ ⟪d,normal d r⟫ ≤ ⟪a,normal d r⟫ := by
  rw [side] at u
  rw [side, side]
  rcases lt_trichotomy ⟪a,orth d⟫ 0 with h|h|h
  · have ht : t ≤ crossing d a := (le_div_iff_of_neg h).mpr (by linarith)
    have hr := (le_div_iff_of_neg h).mp (none _ mem (left.trans_le ht))
    constructor <;> linarith [mul_le_mul_of_nonpos_right (left.trans right).le h.le]
  · simp only [h,mul_zero,add_zero] at u ⊢
    exact ⟨u,u⟩
  · have ht : crossing d a ≤ t := (div_le_iff₀ h).mpr (by linarith)
    have hl := (div_le_iff₀ h).mp (le_of_not_gt fun e => (ht.trans_lt right).not_ge (none _ mem e))
    constructor <;> linarith [mul_le_mul_of_nonneg_right (left.trans right).le h.le]

end UniformDigits.Line
end
