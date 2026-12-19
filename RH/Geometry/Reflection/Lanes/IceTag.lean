import RH.Geometry.Reflection.Lanes.IceLane
import RH.Bounds.Demand.DemandReveal
import RH.Geometry.Sharing.Bounds.PaperTotal
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

open Certified.Watch.Direct SquareCopy
variable {B C X I : Type} [Fintype B] [Nonempty B] [Fintype C]
  [Finite X] [Finite I] [Nonempty I]
  (b : B → Plane) (c : C → Plane) (L : Layout Plane X) (t : I → X → K)

omit [Nonempty I] [Nonempty B] in
private lemma tag_attach (o : B) :
    (attached (L.prod (Layout.shared b I)) (tag B t) (fun z => z.2 o) c).obj =
      tagObj (Sum.elim b c) L t := by
  symm
  rw [tagObj,Raw.obj_eq]
  refine .inl ⟨((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow ..)).trans
    (Equiv.prodAssoc ..).symm, fun _ _ _ h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, fun i => h.2 (.inr i)⟩, ?_⟩
  rintro ⟨x,r⟩
  change tag (B ⊕ C) t (x,r) = if ∀ i, r (.inr i) = r (.inl o)
    then tag B t (x,fun i => r (.inl i)) else 0
  rw [tag_formula _ _ _ (.inl o),tag_formula _ _ _ o]
  simp [Sum.forall,← ite_and,and_comm]

/-- On a fixed list of live tensors each score is a single real linear form. -/
def scoreLine (x : Obj K Plane) : Patch.Line (PriceDescent.Live K Plane) :=
  if h : x = 0 then .fixed 0 else
    .mul (Real.log 2)⁻¹ (.var ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩)

lemma scoreLine_eq (x : Obj K Plane) (u : Ω) :
    (scoreLine x).val (J.val u) = J.score u x := by
  by_cases h : x = 0
  · simp [h,scoreLine]
  rw [J.score_pos u h,div_eq_inv_mul,scoreLine,dite_eq_right h]
  rfl

lemma lower_tag {T : Obj K Plane} (hn : T ≠ 0)
    (he : tagObj (Sum.elim b c) L t = T * (Raw.label K (Sum.elim b c) I).obj) :
    ∀ᶠ u in G, Flat.width (Finset.univ.image b) * bits I + J.score u T ≤
      J.score u (tagObj b L t) := by
  let X₀ := tagObj b L t
  let v := Flat.width (Finset.univ.image b) * bits I
  suffices h : ∀ᶠ u in G, v ≤ J.score u X₀ - J.score u T from
    h.mono fun _ h => le_sub_iff_add_le.mp h
  simp only [← scoreLine_eq]
  apply J.closed.le (f:=.fixed v) (g:=.sub (scoreLine X₀) (scoreLine T))
  intro δ pos
  let o := Classical.arbitrary B
  let M := L.prod (Layout.shared b I)
  let x (z : X × (B → I)) := z.2 o
  have obs : ∀ i : B, ∀ j k, tag B t j ≠ 0 → tag B t k ≠ 0 → M.rel (b i) j k → x j = x k := by
    intro i j k hj hk h
    have eq (z) (nz : tag B t z ≠ 0) : z.2 i = z.2 o := by
      rw [show tag B t z = _ from tag_formula t z.1 z.2 o] at nz
      by_contra ne
      exact nz (ite_eq_right fun a => ne (a i))
    exact (eq j hj).symm.trans ((h.2 i rfl).trans (eq k hk))
  have nz : tagObj b L t ≠ 0 := by
    rw [tagObj_ne,←tagObj_ne (Sum.elim b c) L, he]
    exact mul_ne_zero hn (Raw.label_ne _ _ _)
  let R := (Raw.label K (Sum.elim b c) I).obj
  have nr : R ≠ 0 := Raw.label_ne _ _ _
  have pn := Raw.obj_ne.mp nz
  have paid := reveal_on J.table M (tag B t) x b c pn obs (mul_pos pos Ice.logTwo)
  filter_upwards [eventually_map.mp paid,J.score_mul hn nr,J.score_shared (Sum.elim b c) I]
    with u fee mul full
  change J.score u (attached M (tag B t) x c).obj * log 2 ≤ J.score u X₀ * log 2 + _ + _ at fee
  rw [show (attached M (tag B t) x c).obj = _ from tag_attach b c L t o,he,mul,add_mul] at fee
  unfold R at fee
  rw [full] at fee
  simp only [Patch.Line.val,scoreLine_eq]
  apply le_of_mul_le_mul_right _ Ice.logTwo
  unfold v
  rw [mul_assoc,Certified.Watch.Width.nats]
  linarith only [fee]

end LocalMirror.IceLane
end
