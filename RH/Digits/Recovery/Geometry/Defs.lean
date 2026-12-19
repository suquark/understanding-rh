module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Geometry.Bins
public import RH.Geometry.Width.Cell
import RH.Geometry.Width.Axis
import RH.Tactics.Pulse

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

The input label is copied to the three vertices of Kin. The permutation
is copied to the three outer vertices of S and to the origin.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical RealInnerProductSpace

variable {q : ℕ} (p : Params q)

/-- Bottom vertex of the input triangle. -/
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]

/-- Input sites. -/
def Kinsites : Finset Plane := {p.lowerSite,0,!₂[p.W,p.W]}

/-- Input holding cell. -/
def Kin : Cell := Cell.hull p.Kinsites

/-- Common sites. -/
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}

/-- Common holding cell, available for every pulse node. -/
def Kcom : Cell := Cell.hull p.common

/-- Tip for the up packet in a gap split. -/
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]

/-- Tip for the down packet in a gap split. -/
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]

/-- Holding cell for the up packet. -/
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip

/-- Holding cell for the down packet. -/
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip

/-- Unit of length used for the controller. -/
def extent : ℝ := p.B ^ 6000

/-- The two right triangles with legs 3E and 4E cover the required rectangle. -/
def Ssites : Finset Plane :=
  {!₂[-(3*p.extent),0],!₂[3*p.extent,0],!₂[0,-(4*p.extent)]}

/-- Controller holding cell. -/
def S : Cell := Cell.hull p.Ssites

/-! ### Elementary inclusions -/

theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites]

/-- The point on the negative axis is between 0 and the midpoint of
the other two vertices. Compare their projections along P. -/
theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  apply Cell.hull_le.mpr
  intro x hx
  simp only [common,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Cell.mem_hull p.zero_mem_Kinsites
  · apply p.Kin.mem_iff.mpr
    intro P
    have low := p.Kin.inner_le_support (x:=p.lowerSite)
      (Cell.mem_hull (Finset.mem_insert_self ..)) P
    have top := p.Kin.inner_le_support (x:=!₂[p.W,p.W]) (Cell.mem_hull (by simp [Kinsites])) P
    simp [plane_inner,lowerSite] at low top ⊢
    rcases le_total 0 (P 0) with h | h
    · exact (neg_nonpos.mpr (mul_nonneg p.W_pos.le h)).trans (p.Kin.support_nonneg P)
    · have three : 3 ≤ p.T := by pulse_bound p
      have hz := mul_nonneg (sub_nonneg.mpr three) (mul_nonneg p.W_pos.le (neg_nonneg.mpr h))
      linarith only [low,top,hz]

  · exact Cell.mem_hull (Finset.mem_insert_self ..)

theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left

theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left

/-- Half the sum of the horizontal and downward projection bounds
already dominates the support of the rectangle. -/
theorem S_lower (P : Plane) :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  have l := p.S.inner_le_support (x:=!₂[-(3*p.extent),0]) (Cell.mem_hull (by simp [Ssites])) P
  have r := p.S.inner_le_support (x:=!₂[3*p.extent,0]) (Cell.mem_hull (by simp [Ssites])) P
  have b := p.S.inner_le_support (x:=!₂[0,-(4*p.extent)]) (Cell.mem_hull (by simp [Ssites])) P
  have h := p.S.support_nonneg P
  simp only [plane_inner] at l r b
  simp at l r b
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  change p.extent * _ ≤ _
  rw [mul_add, abs_eq_max_neg, mul_max_of_nonneg _ _ he, mul_max_of_nonneg _ _ he]
  simp only [max_def]
  split_ifs <;> linarith only [l,r,b,h]

private theorem in_control {x y : ℝ}
    (hx : |x| ≤ p.extent) (hy : -p.extent ≤ y) (hn : y ≤ 0) :
    !₂[x,y] ∈ p.S := by
  apply p.S.mem_iff.mpr
  intro P
  refine le_trans ?_ (p.S_lower P)
  change _ ≤ p.extent * _
  rw [plane_inner,mul_add]
  change x * P 0 + y * P 1 ≤ _
  refine add_le_add ((le_abs_self _).trans ?_) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · rw [← neg_mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_left (-P 1) 0) (neg_nonneg.mpr hn)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _))

theorem Kcom_le_S : p.Kcom ≤ p.S := by
  apply Cell.hull_le.mpr
  intro x hx
  have hw : p.W ≤ p.extent := by pulse_bound p unfold [extent]
  have hc : p.W * p.T ≤ p.extent := by pulse_bound p unfold [extent]
  simp only [common,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact p.S.zero_mem
  · exact p.in_control (x:=-p.W) (y:=0) (by rw [abs_neg,abs_of_pos p.W_pos]; exact hw)
      (neg_nonpos.mpr (p.W_pos.le.trans hw)) le_rfl
  · exact p.in_control (x:=-p.W * p.T) (y:=-p.W) (by rw [neg_mul,abs_neg,abs_of_pos (mul_pos p.W_pos p.T_pos)]; exact hc)
      (neg_le_neg hw) (neg_nonpos.mpr p.W_pos.le)

theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  unfold upTip
  apply p.in_control
  · rw [abs_of_nonneg (by have := p.B_pos; positivity)]
    pulse_bound p unfold [extent]
  · exact neg_le_neg (by pulse_bound p unfold [extent])
  · exact neg_nonpos.mpr (pow_nonneg p.B_pos.le _)

private theorem control_axis {x : ℝ} (h : |x| ≤ p.extent) : x • axis ∈ p.S := by
  have : x • axis = !₂[x,0] := by ext i; fin_cases i <;> simp [axis]
  rw [this]
  exact p.in_control h (neg_nonpos.mpr ((abs_nonneg _).trans h)) le_rfl

theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  p.control_axis (by rw [abs_of_pos (by norm_num)]; pulse_bound p unfold [extent])

theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  p.control_axis (by rw [abs_neg,abs_of_pos (by norm_num)]; pulse_bound p unfold [extent])

variable {p}

/-- A wall for a bin gives large support everywhere outside the open sector. -/
def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P

end Params

/-- Choice of walls for the pulse fan. -/
structure Walls {q : ℕ} (p : Params q) where
  sites : p.Bin → Finset Plane
  wall (i : p.Bin) : i.Wall (Cell.hull (sites i))

def Walls.poly {q : ℕ} {p : Params q} (W : Walls p) (i : p.Bin) :=
  Cell.hull (W.sites i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
