module
public import RH.Bounds.Cold.PairedHolds
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]
  {V W : View Plane E} {x : E → A} {s : ι → Finset Plane} {Y : E → k}

omit [Finite E] [Nonempty ι] [Finite A] in
lemma read_separates (hs : V.Separates) (x : E → A) (s : ι → Finset Plane) :
    (V.read x s).Separates := fun _ _ e =>
  Shares.ext (hs (fun t => (e t).1)) ((e 0).2.1 rfl)

omit [Finite E] [Finite ι] [Finite A] in
lemma axis_live (x : E → A) (h : Y ≠ 0) :
    (Y ∘ (Shares.base : Shares ι x → E)) ≠ 0 := by
  intro e
  apply h
  funext a
  obtain ⟨r,rfl⟩ := (Shares.base_surjective (x:=x) (ι:=ι)) a
  exact congrFun e r

lemma seen_order (hv : V.Separates) (hy : Y ≠ 0) (le : V ≤ W) :
    ∀ᶠ u in G, J.toFamily.seen V Y u ≤ J.toFamily.seen W Y u := by
  have hw : W.Separates := fun _ _ e => hv (fun t => le (e t))
  have l := (hv.expand_eq_zero _).not.mpr hy
  have r := (hw.expand_eq_zero _).not.mpr hy
  filter_upwards [J.toFamily.view_ires (trivAV_ultra k) (View.ires_mono _ Y le)]
    with u h
  rwa [J.toFamily.view_live _ _ l,J.toFamily.view_live _ _ r,WithBot.coe_le_coe] at h

lemma free_price (hy : Y ≠ 0) (hv : V.Separates)
    (a : ι → E → A) (ha : ∀ e, ∑ᶠ j, a j e = x e)
    (hz : ∀ j, V.Has 0 (a j)) (h : ∀ j t, t ∈ s j → V.Has t (a j)) :
    ∀ᶠ u in G, J.toFamily.seen (V.read x s) (Y ∘ Shares.base) u =
      J.toFamily.seen V Y u + J.baseline A s u := by
  let B := (⊥ : View Plane Unit).read (fun _ => (0 : A)) s
  have he := V.read_subtract x s a ha hz h
  have hb : B.center = B := by
    unfold B
    rw [View.center_read,show (⊥ : View Plane Unit).center = ⊥ from View.ext fun _ _ _ => by simp]
  have b : ∀ u, J.toFamily.view B 1 u = ↑(J.baseline A s u) := by
    intro u
    rw [baseline,J.coe_center]
    change _ = J.toFamily.view B.center 1 u
    rw [hb]
  have hK := trivAV_ultra k
  have l := (hv.expand_eq_zero _).not.mpr hy
  have r := ((read_separates hv x s).expand_eq_zero _).not.mpr (axis_live (ι:=ι) x hy)
  filter_upwards [J.toFamily.view_equiv hK (Shares.subtract a ha) he.symm
    (T:=Y ∘ Shares.base) (U:=tmul Y 1) (fun _ => (mul_one _).symm),
    J.toFamily.view_prod hK V B Y 1] with u e p
  rw [p,b,J.toFamily.view_live _ _ l,J.toFamily.view_live _ _ r,← WithBot.coe_add,
    WithBot.coe_eq_coe] at e
  exact e

lemma held_price (hy : Y ≠ 0) (hv : V.Separates) (hx : V.Has 0 x)
    (i : ι) (h : ∀ t ∈ s i, V.Has t x) :
    ∀ᶠ u in G, J.toFamily.seen (V.read x s) (Y ∘ Shares.base) u =
      J.toFamily.seen V Y u + J.baseline A s u := by
  let a : ι → E → A := fun j => if j = i then x else 0
  have ha : ∀ e, ∑ᶠ j, a j e = x e := by
    intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [a,hj])]
    simp [a]
  apply J.free_price hy hv a ha
  · intro j; unfold a; split
    · exact hx
    · exact V.has_const _ _
  intro j t ht; unfold a; split
  · subst j; exact h t ht
  · exact V.has_const _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
