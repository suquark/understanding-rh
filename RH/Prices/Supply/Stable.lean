module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Compile
public import RH.Prices.Height.Family
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open scoped Classical Pointwise

namespace Certified
variable {K S I X J : Type} [Field K] {C : Rules K S}

/-- The two actual summands, with a common one-bit label.
The nonzero sum ensures that at least one summand is nonzero. -/
def summands [Finite X] [Finite I] (L : Layout S X) (t : Bool → X → K)
    (g : I → S) (z : (Raw.of L (∑ j, t j)).obj ≠ 0) : Menu K S :=
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g Bool).obj
  ⟨Set.range y, Set.finite_range _, by
    have hn : ∃ j, t j ≠ 0 := by
      by_contra! k
      exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
    obtain ⟨i,hi⟩ := hn
    exact ⟨y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩⟩

/-- Relabelling the alternatives commutes with taking their union.
This also covers maps which identify two alternatives. -/
theorem map_choices (f : I → S) {t : Finset (Menu K I)} (h : t.Nonempty) :
    (t.image (Menu.map f)).sup' (h.image _) id = Menu.map f (t.sup' h id) := by
  apply SetLike.ext
  intro x
  rw [Menu.mem_sup',Menu.mem_map]
  constructor
  · rintro ⟨_,hi,hx⟩
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,e⟩ := Menu.mem_map.mp hx
    exact ⟨y,(Menu.mem_sup' h).mpr ⟨m,hm,hy⟩,e⟩
  rintro ⟨y,hy,e⟩
  obtain ⟨m,hm,eq⟩ := (Menu.mem_sup' h).mp hy
  exact ⟨_,Finset.mem_image_of_mem _ hm,Menu.mem_map.mpr ⟨_,eq,e⟩⟩

end Certified
