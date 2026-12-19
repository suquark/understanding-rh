module
public import RH.Bounds.PrimePowers.Transfer.Wall
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Digits.Corrections.Window.API
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Corrections.Geometry.Motion

/-! Replace every sloping cut by a horizontal threshold on each strip.
Use opposite endpoints of the strip at the two output boundaries. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
open Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
variable {p : Params}

namespace Frame

variable (c : Frame p)

def shiftDir : Plane := !₂[1, c.Ix.hi]

def shift (P : Plane) (s : ℝ) := P + (s - P 0) • c.shiftDir

@[simp] lemma shift_fst (P : Plane) (s : ℝ) : c.shift P s 0 = s := by
  simp [shift, shiftDir]

@[simp] lemma ell_shift (P : Plane) (s : ℝ) : c.ell (c.shift P s) = c.ell P := by
  rw [ell_eq,shift_fst,ell_eq]
  simp [shift,shiftDir]
  ring

@[simp] lemma shift_id (P : Plane) : c.shift P (P 0) = P := by simp [shift]

end Frame

namespace Grid
variable {c : Frame p} (g : Grid c)

/-- On the region used by the backward estimate, boxes admit a true point
of the selected bin with the same ℓ and horizontal error ≤ 2ε. -/
def Box (ε : ℝ) (i : g.Bin) (P : Plane) : Prop :=
  0.8 ≤ c.ell P → P 0 ≤ 1.2 →
    (∃ t : ℝ, |t - P 0| ≤ 2*ε ∧ c.shift P t ∈ g.fan.cover i) ∧
    (c.Iw.interior P → i ∈ g.ends)

end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
