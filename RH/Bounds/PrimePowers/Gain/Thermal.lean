module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Gain.Statement

/-!
# Thermal-vs-cold step: interface in the proof of activation

We isolate this statement to keep the differentiation argument independent
of the virtual-path and local comparison machinery.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/-- Each request covers every point of strict loss. -/
def Covered (p : Nat.Primes) (c : ℝ) (plus minus : Tent) (B : TagRequest) : Prop :=
  0 < B.margin ∧
    ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) →
      plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (B.order * dLog p) ∧
      ∀ g, B.condition g → plus.W (P 0) + B.margin ≤ g P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
