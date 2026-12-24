import RH.Digits.Depth.BinaryDepth

/-!
The geometric inputs to a fan are independent of the formal split.
Only supports of the actual cells and the positions of the original
open sectors occur in Wall.
-/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare
noncomputable section

variable {p : BinarySquare.Profile} {m : ℕ}

/-- The exterior pieces can use any invalid bin, e.g. the singleton
U+1. The two very small coordinates in `cone` cover the vertices where
the holding is light despite the direction missing the open sector. -/
structure Wall (G : Grid p) (bin : Fin m → Bin) (K : Fin m → Cell) : Prop where
  separate : ∀ P i j, i ≠ j → 1/2 < P.1 →
    5 ≤ max ((K i).support (vec P)) ((K j).support (vec P))
  grid : ∀ i P, (K i).support (vec P) < 5 → 1/2 < P.1 → G.valid (bin i)
  cone : ∀ i, G.valid (bin i) → ∀ P, (K i).support (vec P) < 5 →
    (0 < P.1 ∧ (bin i).mem (P.2/P.1)) ∨ (|P.1| ≤ G.δ ∧ |P.2| ≤ G.δ)

def weight (K : Cell) (P : Point) := K.support (vec P)

theorem weight_eval (K : Cell) (P : Plane) : weight K (point P) = K.support P := by
  rw [weight, vec_point]

variable {E : Type} {D : Depth 2 E} {γ : ℝ} {hγ : 0 ≤ γ}

theorem wall_local {G : Grid p} {bin : Fin m → Bin} {K : Fin m → Cell}
    (w : Wall G bin K) (i : Fin m) {x : Packet (rules D hγ) p}
    (eq : x.h = weight (K i)) : G.Local x (bin i) := by
  constructor
  · rw [eq]
    exact fun P h q => w.grid i P h (by linarith only [q.1,p.eta])
  · rw [eq]; exact w.cone i

end
end UniformDigits.BinaryDepth
