module
public import RH.Bounds.Lower.DemandCenter
public import RH.Coefficients.Wires.FireView
public import RH.Geometry.Sharing.Lanes.PaperLabel
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Flat.Cap
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

lemma restrict {x y : Live k Plane} (h : x.val.Res y.val) :
    ∀ᶠ u in G, b.val u y ≤ b.val u x := b.exact.restrict h

variable (A : Type) [Finite A] [Nonempty A]

lemma header_bound (s : Finset Plane) (hs : s.Nonempty) :
    ∀ᶠ u in G, b.val u (header k s A) ≤ Flat.width s * log (Nat.card A) := by
  apply b.closed.le (f:=.var (header k s A)) (g:=.fixed (Flat.width s * log (Nat.card A)))
  intro δ hd
  have h : shared s A k ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩
  filter_upwards [b.laws.label s A hs δ hd] with u e
  rw [read_of _ h,WithBot.coe_le_coe] at e
  exact e

section
variable {K : Type} [Field K] (J : Ice G K)

lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The finite table records nats. Here the unit reference is the vertical bit.
The zero tensor is never charged a positive amount. -/
def score := bitsAt J.val

theorem width_reading : Width.Reading (G.map J.score) :=
  read_wires J.exact.mul (fun h => J.restrict h) J.channelNear

@[simp] lemma score_zero (u) : J.score u 0 = 0 := dite_eq_left rfl

lemma score_pos (u) {x : Obj K Plane} (h : x ≠ 0) :
    J.score u x = J.val u ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ / Real.log 2 :=
  dite_eq_right h

lemma score_nn (x : Obj K Plane) : ∀ᶠ u in G, 0 ≤ J.score u x := by
  obtain rfl|h := eq_or_ne x 0
  · exact Eventually.of_forall fun u => (J.score_zero u).ge
  simp only [score_pos _ _ h]
  exact (J.nn _).mono fun _ z => div_nonneg z logTwo.le

lemma score_mul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ u in G, J.score u (x*y) = J.score u x + J.score u y :=
  eventually_map.mp (J.width_reading.mul hx hy)

lemma score_pow {x : Obj K Plane} (hx : x ≠ 0) (n : ℕ) :
    ∀ᶠ u in G, J.score u (x^n) = n * J.score u x :=
  eventually_map.mp (J.width_reading.toProducts.power hx n)

lemma score_res {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ u in G, J.score u y ≤ J.score u x :=
  eventually_map.mp (J.width_reading.res h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
