-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Cold.IceMany
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Digits.Labels.CenteredPrice
public import RH.Digits.Labels.Holds
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {S : Type} {a b : ℝ}

lemma see_mix (V : View S E) (f g : S → Plane) (T : E → k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∀ᶠ u in G, J.toFamily.see (V.map (a • f + b • g)) T u ≤
      a * J.toFamily.see (V.map f) T u + b * J.toFamily.see (V.map g) T u := by
  let r := J.toFamily
  have lin : ∀ᶠ u in G, r.real (V.layout.map (a • f + b • g)) (V.expand T) u ≤
      a * r.real (V.layout.map f) (V.expand T) u + b * r.real (V.layout.map g) (V.expand T) u := by
    by_cases e : V.expand T = 0
    · simp [e,Family.real]
    rw [show a = 1-b by linarith]
    exact r.convex J.closed _ _ e f g ⟨hb,by linarith⟩
  have hv := trivAV_ultra k
  filter_upwards [J.toFamily.see_map hv V f T,J.toFamily.see_map hv V g T,
    J.toFamily.see_map hv V (a • f + b • g) T,lin] with u p q t l
  rw [p,q,t]
  exact l

lemma join_mix (V : View Plane E) (W : View S E) (f g : S → Plane) (Y : E → k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∀ᶠ u in G, J.toFamily.seen (V ⊔ W.map (a • f + b • g)) Y u ≤
      a * J.toFamily.seen (V ⊔ W.map f) Y u + b * J.toFamily.seen (V ⊔ W.map g) Y u := by
  let R := V.map (Sum.inl : Plane → Plane ⊕ S) ⊔ W.map Sum.inr
  have e (f : S → Plane) : R.map (Sum.elim id f) = V ⊔ W.map f := by
    unfold R
    rw [View.map_sup,View.map_map,View.map_map]
    change V.map id ⊔ W.map f = _
    rw [View.map_id]
  have mix : a • Sum.elim id f + b • Sum.elim id g = Sum.elim id (a • f + b • g) := by
    funext i
    cases i <;> simp [← add_smul,hab]
  have h := J.see_mix R (Sum.elim id f) (Sum.elim id g) Y ha hb hab
  rw [mix,e,e,e] at h
  exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
