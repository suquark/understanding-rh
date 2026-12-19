module
public import RH.Bounds.Lower.DemandIce
public import RH.Digits.Labels.CenteredPrice
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

def cost (V : View Plane E) (T : E → k) (u : Ω) := read (b.val u) V.layout (V.expand T)
def center (V : View Plane E) (u : Ω) := (b.cost V.center 1 u).unbotD 0

lemma cost_zero (V : View Plane E) (T : E → k) (u : Ω) :
    b.cost V T u = ⊥ ↔ V.expand T = 0 := by
  by_cases e : V.expand T = 0
  · simp [cost,e]
  simp [cost,read_of _ e,e]

lemma center_eq (V : View Plane E) (u : Ω) :
    b.center V u = b.toFamily.real V.center.layout (V.center.expand (1 : E → k)) u := rfl

omit [Finite E] in lemma center_live [Nonempty E] (V : View Plane E) :
    V.center.expand (1 : E → k) ≠ 0 :=
  (V.separates_center.expand_eq_zero _).not.mpr one_ne_zero

lemma fixed_center [Nonempty E] (V : View Plane E) (u : Ω) :
    b.center V u = b.val u (Live.of V.center.layout (V.center.expand (1 : E → k))
      (center_live V)) := by
  rw [b.center_eq,b.toFamily.on_live _ _ (center_live V)]

lemma coe_center [Nonempty E] (V : View Plane E) (u : Ω) :
    (↑(b.center V u) : WithBot ℝ) = b.cost V.center 1 u :=
  lift_unbotD ((b.cost_zero _ _ _).not.mpr (center_live V))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
