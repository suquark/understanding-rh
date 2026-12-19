module
public import RH.Bounds.Lower.DemandNil
public import RH.Bounds.Demand.DemandCombine
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

open Graded Panel Bose Bose.Paper
variable {R : Type} [CommRing R] (ρ : R →+* k) {t : ℝ} [Nonempty E]

attribute [local implicit_reducible] Bose.map
variable {α : Type} [Fintype α]

abbrev listFor (V : View Plane E) (M : α → Mask) (x : α → E → R) (t : ℝ) :=
  ((V.maskBose M x).map ρ).graded t 1

def net (V : View Plane E) (M : α → Mask) (x : α → E → R) (t : ℝ)
    (a : (listFor ρ V M x t).LiveTest) (u : Ω) :=
  b.toFamily.grade (listFor ρ V M x t) a u - ∑ i, (M i).dummy t

omit [Nonempty E] in
lemma as_rows (V : View Plane E) (M : α → Mask) (x : α → E → R) :
    showRows G (b.net ρ V M x t) = b.toFamily.bose ρ t (V.maskBose M x) 1 +
      value G (-Bose.Paper.bill M t) := by
  rw [Family.bose,Family.graded,add_value,Bose.Paper.bill,finsum_eq_sum_of_fintype]
  rfl

lemma fair (V : View Plane E) (M : α → Mask) (x : α → E → R) (ht : 0 < t) :
    Costs G (fun (_ : Unit) => b.center V) (b.net ρ V M x t) 0 := by
  rw [← le_rows,as_rows]
  have h := add_le_add_left (b.under_masks ρ V M x ht) (value G (-Bose.Paper.bill M t))
  rwa [add_assoc,← value_add,add_neg_cancel,value_zero,add_zero] at h

variable {q : ℕ} [Fact q.Prime] (J : Ice G (ZMod q))
    (φ : R →+* ZMod q) {M : α → Mask} {x : α → E → R}

lemma add_copy {v : ℝ} {y : E → ZMod q}
    (h : Activation.Extraction.Reach q v M (fun i => φ ∘ x i) y) (hv : 0 < v)
    {B : ℝ} (hb : 0 < B) (cap : ∀ i : α, ∀ p : Plane, (M i).profile p ≤ B)
    (hM : ∀ i, (M i).profile 0 < 0) (V : View Plane E) (ht : 0 < t) :
    Costs G (J.net φ (V ⊔ View.copy (v • axis) y) M x t) (J.net φ V M x t) (B/t) := by
  rw [← toCosts,as_rows,as_rows,add_right_comm _ (value G (-Bose.Paper.bill M t))]
  exact add_le_add_left (J.toFamily.reached φ h hv hb cap hM V ht) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
