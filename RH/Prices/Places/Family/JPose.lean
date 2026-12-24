module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.JHit
public import RH.Prices.Requests.CommonStep
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Family
variable (r : Family G v X)
variable {A Y R : Type} [Finite Y] [Finite R]

variable {J : Type} [Fintype I]
/-- Distance is already expressed in natural-log units. The wire
accuracy one is fixed before the powers used for the joint comparison. -/
private def quoted [Nonempty I] (cal : r.Calibrated) : Quotation G v (fee X) where
  money := r.money
  σ := 1
  loss := r.loss
  slack_nn := zero_le_one
  loss_nn := r.loss_nn
  self := self
  comm := comm
  comap := r.comap
  product := r.product
  wired := fun a b J _ _ => by
    have e := r.wired a b J zero_lt_one
    rw [show r.length = fun _ => dist from cal] at e
    exact e
  power := r.power
  bounded := r.bounded
  via_table := r.via_table
  sum_hit := r.sum_hit

lemma upper [Nonempty I] (cal : r.Calibrated) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q z : J → I) (hz : ∀ i, Pose.Between (fee X) (p i) (q i) (z i) t)
    (s : Finset J) (static : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, r.money (L.map z) T w ≤
      (1-t)*r.money (L.map p) T w + t*r.money (L.map q) T w + ε :=
  (r.quoted cal).upper ht p q z hz s static L T ne pos

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
