-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Compatibility.H17Session

/-! Every estimate below takes a fixed object as input. A larger finite
list of objects and a smaller error bound suffice for it. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting
open scoped Classical

namespace Desk
variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s)

def back (i : Obj K Plane) := Obj.map (Subtype.val : d.S → Plane) (d.project i)

lemma fixed_ticket {X : Type} [Finite X] (L : Layout Plane X) (h : L.supp ⊆ d.S)
    (T : X → K) : d.back (ticket L T) = ticket L T := by
  change ticket ((L.map (returnTo d.y)).map Subtype.val) T = _
  rw [d.fixed h]

def ord (i : Obj K Plane) := topOrder v.val (d.project i)

def amount (i : Obj K Plane) := (d.ord v i:ℝ) * Real.log v.val.resPrime.val

theorem get (i : Obj K Plane) (hi : i ≠ 0) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, d.amount v i - δ ≤ a.P v i ∧
      a.P v i ≤ a.H (d.back i) + d.amount v i + δ := by
  filter_upwards [d.need Z i hi,d.size Z (half_pos hd)] with a m sl
  have up := (a.valid v).1 _ m
  have e : 2*a.h ≤ δ := by linarith only [sl]
  refine ⟨?_,up.trans (add_le_add_right e _)⟩
  have nn : 0 ≤ a.h := by unfold PageData.h; positivity
  exact (sub_le_self _ hd.le).trans (le_add_of_nonneg_right (by positivity))

theorem product (x y : Obj K Plane) (hx : x ≠ 0) (hy : y ≠ 0) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z,
      |a.P v (x*y) - (a.P v x + a.P v y)| ≤ δ := by
  filter_upwards [d.need Z x hx,d.need Z y hy,d.need Z (x*y) (mul_ne_zero hx hy),
    d.size Z (show 0 < δ/6 by positivity)] with a i j ij sl
  unfold PageData.h at sl
  simp only [map_mul] at ij
  simp only [PageData.P,map_mul]
  exact ((a.valid v).2.1 _ i _ j ij).trans (by linarith only [sl])

theorem normalized (hd : 0 < δ) : ∀ᶠ a in d.requests Z, |a.P v 1| ≤ δ := by
  simpa using d.product Z v 1 1 one_ne_zero one_ne_zero hd

theorem score (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z,
      -recorded a.H a.P d.target (Charges.mass d.z) ≤ δ := by
  let C := (Fintype.card ↥d.s:ℝ)
  have pos : 0 < 1 + 3*C := by unfold C; positivity
  filter_upwards [d.size Z (div_pos hd pos)] with a sl
  apply (neg_le.mp a.balance).trans
  change a.h + C*(3*a.h) ≤ δ
  linarith only [(le_div_iff₀ pos).mp sl]

end Desk
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
