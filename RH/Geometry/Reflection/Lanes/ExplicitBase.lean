import RH.Digits.Comparison.BinaryInitialWire

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Topology Real LocalMirror.IceLane Twist
open UniformDigits.BinaryInitial
open scoped Classical

noncomputable section
namespace BinaryExplicit

def left (E : ℝ) : Plane := !₂[-3*E,0]
def right (E : ℝ) : Plane := !₂[3*E,0]
def axis (E : ℝ) : Finset Plane := {0, left E, right E}

end BinaryExplicit
