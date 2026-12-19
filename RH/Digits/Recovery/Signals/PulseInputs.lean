module
public import RH.Digits.Recovery.Geometry.ExactFan

/-! The four holding sets and the one slope fan read by the digit pulse. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor Resonance

@[expose] public section

def common (b : ℚ) : Finset Coord :=
  let w := b ^ 5000
  {0,![-w,0],![-w*b^120,-w]}

def upward (b : ℚ) : Finset Coord := insert ![3*b^10,-(b^210)] (common b)
def downward (b : ℚ) : Finset Coord := insert ![3*b^10,b^210] (common b)

open scoped Classical
variable {q : ℕ} {p : Params q} {b : ℚ}

theorem common_spec (e : (b:ℝ) = p.B) : (common b).image point = p.common := by
  simp only [common,Finset.image_insert,Finset.image_singleton,point_zero,point_pair,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_zero,e]
  rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
