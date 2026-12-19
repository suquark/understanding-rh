module
public import RH.Digits.Progress.DemandPairLedger
public import RH.Bounds.Lower.DemandBasic
import all RH.Digits.Addition.Diagonal
import RH.Digits.Labels.Representation
import RH.Digits.Arithmetic.Residue
import RH.Geometry.Width.Width
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance 
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] 
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

open Read Profile
private lemma price_three_pair (A : Type) [AddCommGroup A] [Finite A]
    (a : Finset Plane) (t : Fin 3 → Finset Plane) :
    ∀ᶠ u in G, Real.log (Nat.card A) * ((mask t ⊔ span a).mass - (span a).mass) ≤
      J.maskCost (View.copies a (id : A → A)) id t u := by
  filter_upwards [J.maskCost_copies A a t,J.freshCost_eq_value A t,
    J.freshCost_eq_value A (Sum.elim (fun _ : Unit => a) t)] with u l r j
  rw [l,r,j,mask_sumElim,mask_const,inf_comm,mul_sub]
  exact (le_refl (value A (mask t ⊔ span a) - value A (span a))).trans_eq
    (sub_eq_sub_iff_add_eq_add.mpr (value_modular A (mask t) (span a)).symm).symm

private lemma read_from_sites_pair (plan : Plan) (m n : ℕ) (a : Finset Plane)
    (t : Fin 3 → Finset Plane) :
    ∀ᶠ u in G, n * (m * log Q.q) * ((mask t ⊔ span a).mass - (span a).mass) ≤
      J.maskCost (diagonal Q plan m n a) (residue Q m (joined Q plan m)) t u := by
  have e : residue (n := n) Q m (joined Q plan m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_joined ..
  rw [e,diagonal,Function.comp_def]
  filter_upwards [J.maskCost_prod_fst (View.copies a (id : (Fin n → ZMod (Q.q ^ m)) → _))
    (View.copies a (id : (Fin n → ZMod (Q.q ^ plan.extra)) → _)) id t,
    price_three_pair (J:=J) (Fin n → ZMod (Q.q ^ m)) a t] with u p h
  rw [p]
  rwa [log_card_vec] at h

private lemma price_diagonal_pair (plan : Plan) (m n : ℕ) (a : Finset Plane) :
    ∀ᶠ u in G, J.center (diagonal Q plan m n a) u =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (plan.extra * log Q.q)) := by
  filter_upwards [J.center_prod (View.copies a (id : (Fin n → ZMod (Q.q ^ m)) → _))
    (View.copies a (id : (Fin n → ZMod (Q.q ^ plan.extra)) → _)),
    J.center_copies_width (Fin n → ZMod (Q.q ^ m)) a,
    J.center_copies_width (Fin n → ZMod (Q.q ^ plan.extra)) a] with u h l r
  rw [diagonal,h,l,r,log_card_vec,log_card_vec]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
