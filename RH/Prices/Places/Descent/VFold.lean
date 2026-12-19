module
public import RH.Prices.Places.Family.JGround
public import Mathlib.Data.Nat.Log
import RH.Finite.SumDepth
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k S X : Type} [Field k] {v : AbsoluteValue k ℝ}
    {W : Finset S → ℝ} {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k S → ℝ}

namespace Ground
variable (h : Ground G W v F)
include h

variable [Finite X] {s : Finset S} (hs : s.Nonempty) (L : Layout S X) (hl : L.supp ⊆ s)
    (C : Ω → WithBot ℝ)
include hs hl

def tax (W : Finset S → ℝ) (s : Finset S) (n : ℕ) :=
  (Nat.clog 2 n:ℝ)*(W s*log 2+1)

lemma combine {J : Type} [Fintype J] (T : J → X → k)
    (cap : ∀ i, ∀ᶠ u in G, read (F u) L (T i) ≤ C u) :
    ∀ᶠ u in G, read (F u) L (∑ i, T i) ≤ C u + ↑(tax W s (Fintype.card J)) := by
  let P (d : ℕ) (t : X → k) := ∀ᶠ u in G,
    read (F u) L t ≤ C u + ↑((d:ℝ)*(W s*log 2+1))
  have step (d : ℕ) (a b) (x : P d a) (y : P d b) : P (d+1) (a+b) := by
    filter_upwards [h.toLocal.binary s L a b hs hl (h.nn s hs) one_pos,x,y] with u add left right
    rw [Nat.cast_succ,add_mul,one_mul,WithBot.coe_add,←add_assoc]
    exact add.trans (add_le_add_left (max_le left right) _)
  exact OAI.NumberTheory.sum_depth P step T
    (Nat.le_pow_clog (by decide : 1 < 2) _) (by simp [P]) (by simpa [P] using cap)
end Ground
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
