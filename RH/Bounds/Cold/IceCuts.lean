module
public import RH.Bounds.Cold.IceCosts
import all RH.Digits.Recovery.Circuits.Realization
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct.WindowCost
open Kit Fan Birth NumberField Resonance Primes
variable {K : Type} [Field K] (Z : Kit K) {Ω : Type*} {G : Filter Ω}
  {D E F : Type} [Field D] [Finite E] [Finite F]
  {S T U : State} {a b : ℝ}

theorem cuts (J : Ice G D) {f : T.E → S.E} (h : CutsAt S T f a) : changeCost Z J S T a := by
  induction h with
  | stable S =>
    intro δ pos
    exact .of_forall fun _ => by simpa only [sub_self,zero_add] using pos.le
  | weaken _ le ih => exact ih.mono le
  | concat _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | split P S x A B q U hu hx fit cost defect =>
    intro δ pos
    filter_upwards [tendsto_fst.eventually (split_charge (trial_table Z) P x A B S.view q U hu hx fit cost defect pos),
      tendsto_snd.eventually (J.lower_exact P x A B S.view)] with z hi lo
    exact hi.trans (add_le_add (add_le_add lo le_rfl) le_rfl)

theorem independent {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (J : Ice G D) (V : ∀ i, View Plane (A i))
    (h : ∀ i, below Z J (V i)) : below Z J (View.pi V) := by
  intro δ pos
  let r := δ / ((Fintype.card I:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have enough : r * ((Fintype.card I:ℝ)+1) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [tendsto_fst.eventually (batch (trial_table Z) V),tendsto_snd.eventually (J.center_pi V),
    eventually_all.mpr (fun i => h i _ hr)] with p eq rhs steps
  rw [eq,rhs]
  have le := Finset.sum_le_sum (s:=(Finset.univ : Finset I)) (fun i _ => steps i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
  linarith only [le,enough,hr]

theorem copied_array {I : Type} [Fintype I] (J : Ice G D) (A : Type) [Finite A] [Nonempty A]
    (s : I → Finset Plane) :
    below Z J (View.pi fun i => View.copies (s i) (id : A → A)) :=
  independent Z J _ fun i => labels Z J A (s i)

theorem pads (J : Ice G D) {V : View Plane E} (h : Clock.Copied V) :
    below Z J V := by
  cases h with
  | ofSites A s => exact copied_array Z J A s

open Reflection.Mirror
variable {L : Type} [Field L] [NumberField L] {Q : DigitPrime L}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}
    {n : ℕ} {p : Params Q.q}

set_option maxHeartbeats 500000 in
lemma base (J : Ice G (ZMod Q.q)) (p : Params Q.q) (n : ℕ) :
    below Z J (Initial.start p n).view := by
  unfold Initial.start
  dsimp only
  apply tensor
  · change below Z J ((View.copies _ id).prod (View.copies _ id))
    exact tensor (labels Z J _ _) (labels Z J _ _)
  exact labels Z J _ _

theorem pulse_price (J : Ice G (ZMod Q.q)) (h : Tuned Q p d)
    (r : Realization Q p n) : extraCost Z J r.T.view (n * (1 / d.R)) := by
  have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
  refine ((noCharge (base Z J p n)).follow (cuts Z J r.born.path)).mono ?_
  rw [zero_add, ← h.B,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) p.B_pos (le_self_pow₀ h₁ (by decide))

end Certified.Watch.Direct.WindowCost
end
