-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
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

open Certified.Watch Certified.Watch.Direct
variable {B C X I : Type} [Fintype B] [Nonempty B] [Fintype C]
  [Finite X] [Finite I] [Nonempty I]
  (b : B → Plane) (c : C → Plane) (L : Layout Plane X) (t : I → X → K)

/- Use one independent summand for each tag value. Its index remains
available at every listed site. -/
omit [Nonempty I] in
lemma tag_view :
    let V := L.view.comap (Prod.fst : X × I → X) ⊔
      View.copies (Finset.univ.image b) Prod.snd
    let U : X × I → K := fun z => t z.2 z.1
    (seen V U).Res (tagObj b L t) ∧ (tagObj b L t).Res (seen V U) := by
  intro V U
  let M := L.prod (Layout.shared b I)
  let f (z : X × I) := (z.1,fun _ : B => z.2)
  let o := Classical.arbitrary B
  have inj : Function.Injective f := fun _ _ h =>
    Prod.ext (congrArg (fun y : X × (B → I) => y.1) h) (congrArg (fun y : X × (B → I) => y.2 o) h)
  have eq : M.view.comap f = V := by
    ext z i j
    simp only [View.rel_comap,Layout.rel_view,M,Layout.rel_prod,Layout.shared,
      Layout.rel_pi,Layout.rel_atom,V,View.rel_sup,View.rel_copies,Finset.mem_image,
      Finset.mem_univ,true_and,f]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨h,?_⟩
      rintro ⟨k,rfl⟩
      exact h' k rfl
    · exact fun h => ⟨h.1, fun k e => h.2 ⟨k,e.symm⟩⟩
  have pushed : View.push f U = tag B t := by
    funext z
    by_cases h : z ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      rw [View.push_injective _ inj]
      exact (tag_at_const t _ _).symm
    rw [View.push_of_notMem _ _ h]
    obtain ⟨x,r⟩ := z
    rw [tag_formula t x r o]
    exact (ite_eq_right fun e => h ⟨(x,r o),Prod.ext rfl (funext fun i => (e i).symm)⟩).symm
  have lo := View.ires_to_expand (⊤ : Subring K) U M f eq.ge
  have hi := View.ires_of_expand (⊤ : Subring K) U M f eq.le
  rw [pushed] at lo hi
  exact ⟨Obj.res_obj.mpr hi.res,Obj.res_obj.mpr lo.res⟩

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
  let V := L.view.comap (Prod.fst : X × I → X)
  let x := (Prod.snd : X × I → I)
  let U : X × I → K := fun z => t z.2 z.1
  let P := Finset.univ.image b
  let Q := Finset.univ.image c
  have sites : Finset.univ.image (Sum.elim b c) = P ∪ Q := by
    ext a
    simp [P,Q,Sum.exists]
  have before : (tagObj b L t).Res (seen (V ⊔ View.copies P x) U) :=
    (tag_view b L t).2
  have after : (seen (V ⊔ View.copies P x ⊔ View.copies Q x) U).Res
      (tagObj (Sum.elim b c) L t) := by
    rw [sup_assoc,← View.copies_union,← sites]
    exact (tag_view (Sum.elim b c) L t).1
  let R := (Raw.label K (Sum.elim b c) I).obj
  have nr : R ≠ 0 := Raw.label_ne _ _ _
  have live : seen (V ⊔ View.copies P x) U ≠ 0 := by
    have eq := (tag_view b L t).1
    apply eq.ne
    rw [tagObj_ne,←tagObj_ne (Sum.elim b c) L, he]
    exact mul_ne_zero hn nr
  have paid := exposure J.table (V ⊔ View.copies P x) U x P Q (Finset.univ_nonempty.image b)
    (fun _ hi => (View.has_copies hi x).mono le_sup_right)
    (Raw.obj_ne.mp live) (mul_pos pos Ice.logTwo)
  filter_upwards [eventually_map.mp paid,J.score_mul hn nr,J.score_shared (Sum.elim b c) I,
    J.score_res before, J.score_res after] with u fee mul full left right
  have up := mul_le_mul_of_nonneg_right left Ice.logTwo.le
  have down := mul_le_mul_of_nonneg_right right Ice.logTwo.le
  rw [he,mul,add_mul] at down
  unfold R at down
  rw [full,sites] at down
  simp only [Patch.Line.val,scoreLine_eq]
  apply le_of_mul_le_mul_right _ Ice.logTwo
  unfold v
  rw [mul_assoc,Certified.Watch.Width.nats]
  unfold X₀
  unfold P at *
  linarith only [fee,up,down]

end LocalMirror.IceLane
end
