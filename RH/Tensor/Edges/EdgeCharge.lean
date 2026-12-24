module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.EdgeBudget

/-! On a finite set of sites a common bit pays for the choice of summand. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit.MovingEdges
variable {K I X : Type} [Field K] [Fintype I] {B : Kit K} {d : Distance I}
  {Ω : Type*} {F : Filter Ω}
  (r : MovingEdges B d F)

abbrev money [Finite X] (L : Layout I X) (T : X → K) (w : Ω) : ℝ :=
  r.price w (Raw.of L T).obj

variable [Finite X]

/-- The finite comparison lists one singleton for each nonzero right entry.
Read the chosen entry on the same row, including when alternatives coincide. -/
lemma choose_entry (r : MovingEdges B d F) {x : Obj K I} (hx : x ≠ 0)
    (V : Menu K I) (pay : (B.rules I).use (Menu.single x hx) (atoms V)) :
    ∀ᶠ w in F, ∃ y ∈ V, y ≠ 0 ∧ r.price w x ≤ r.price w y := by
  have live (i) (h : i ∈ atoms V) : Menu.Atom i := by
    obtain ⟨_,_,ny,rfl⟩ := mem_atoms.mp h
    exact Menu.atom ny
  filter_upwards [r.law.trade hx _ live pay] with w hit
  obtain ⟨_,mem,z,hz,le⟩ := hit
  obtain ⟨y,hy,ny,rfl⟩ := mem_atoms.mp mem
  exact ⟨y,hy,ny,(show z = y from hz) ▸ le⟩

lemma sum_with_label {J : Type} [Finite J] (r : MovingEdges B d F) (L : Layout I X) (t : Bool → X → K)
    (nz : (∑ j, t j) ≠ 0) (g : J → I) (sub : L.supp ⊆ Set.range g) :
    ∀ᶠ w in F, ∃ j, t j ≠ 0 ∧
      r.money L (∑ j, t j) w ≤ r.money L (t j) w + r.price w (Raw.label K g Bool).obj := by
  have n : (Raw.of L (∑ j, t j)).obj ≠ 0 := Raw.obj_ne.mpr nz
  let V := summands L t g n
  have pay := (B.sums I) L t g sub n
  have h : ∀ᶠ w in F, ∀ j, (Raw.of L (t j)).obj ≠ 0 →
      r.price w ((Raw.of L (t j)).obj * (Raw.label K g Bool).obj) =
        r.money L (t j) w + r.price w (Raw.label K g Bool).obj := by
    apply eventually_all.mpr
    intro j
    by_cases z : (Raw.of L (t j)).obj = 0
    · exact Eventually.of_forall fun _ hn => (hn z).elim
    exact (r.mul z (Raw.label_ne K g Bool)).mono fun _ a _ => a
  filter_upwards [r.choose_entry n V pay,h] with w hit h
  obtain ⟨y,hy,ny,p⟩ := hit
  obtain ⟨j,rfl⟩ := (show ∃ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj = y from hy)
  have nj := (mul_ne_zero_iff.mp ny).1
  exact ⟨j,Raw.obj_ne.mp nj,p.trans_eq (h j nj)⟩

lemma sum_hit (r : MovingEdges B d F) (L : Layout I X) (t : Bool → X → K)
    (nz : (∑ j, t j) ≠ 0) :
    ∀ᶠ w in F, ∃ j, t j ≠ 0 ∧
      r.money L (∑ j, t j) w ≤ r.money L (t j) w + r.price w (Raw.label K (id : I → I) Bool).obj :=
  r.sum_with_label L t nz id (by simp)

end Certified.Kit.MovingEdges
end
