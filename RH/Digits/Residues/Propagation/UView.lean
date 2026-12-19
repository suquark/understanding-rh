module
public import RH.Bounds.Cold.PairedExtension
public import RH.Digits.Recovery.Low.PairedDigit
import all RH.Digits.Recovery.Circuits.Realization
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Filter PriceDescent.Window
open Primes NumberField Reflection.Mirror Birth
open scoped Classical
variable {Ω : Type*} {G : Filter Ω}

namespace Initial
variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ) (J : Ice G (ZMod q))

lemma row_extra (D : Finset Plane) :
    ∀ᶠ u in G, J.center ((start p n).view ⊔ extra D) u =
      J.center (start p n).view u + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  let B := baseView q n p.Ssites p.Kinsites
  let C (d : Finset Plane) := View.copies d (id : (Fin n → ZMod q) → _)
  filter_upwards [J.center_prod B (C (p.Kinsites ∪ D)), J.center_prod B (C p.Kinsites),
    J.center_copies_width (Fin n → ZMod q) (p.Kinsites ∪ D),
    J.center_copies_width (Fin n → ZMod q) p.Kinsites] with u x y z w
  rw [start_extra]
  change J.center (B.prod (C _)) _ = J.center (B.prod (C _)) _ + _
  rw [x,y]
  unfold C
  rw [z,w,hx,hn]
  unfold toll Params.Kin
  ring

lemma row_reveal (D : Finset Plane) :
    ∀ᶠ u in G,
    J.center ((start p n).view ⊔ extra D ⊔ reveal) u - J.center ((start p n).view ⊔ extra D) u =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) u -
      J.center (baseView q n p.Ssites p.Kinsites) u := by
  let B := baseView q n p.Ssites p.Kinsites
  let C := View.copies (p.Kinsites ∪ D) (id : (Fin n → ZMod q) → _)
  filter_upwards [J.center_prod (B ⊔ View.copy !₂[-1, 1] permuted) C, J.center_prod B C] with u a b
  rw [start_extra_reveal,start_extra,a,b,add_sub_add_right_eq_sub]
end Initial

namespace Realization
open Initial
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
    (r : Realization Q p n) (J : Ice G (ZMod Q.q))

lemma joint_rows (D : Finset Plane) :
    ∀ᶠ u in G, J.center r.T.view u + n * Initial.toll p D ≤ J.center (r.star D) u + n / p.B ^ 120 ∧
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) u -
      J.center (baseView Q.q n p.Ssites p.Kinsites) u ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) u -
      J.center (r.star D) u + n / p.B ^ 120 := by
  filter_upwards [J.path_compare r.born ⊥ (extra D),
    J.path_compare r.born (extra D) (extra D ⊔ reveal),
    row_extra p n J D,row_reveal p n J D] with u a b c d
  constructor
  · rw [View.comap_bot,sup_bot_eq,sup_bot_eq,c] at a
    unfold star
    linarith only [a]
  · rw [← d,r.copy_b,star,sup_assoc,sup_assoc]
    rw [View.comap_sup] at b
    linarith only [b]
end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
