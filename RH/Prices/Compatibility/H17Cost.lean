module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Compatibility.H17Shifts

/-! Each long wire costs one bit in the ordinary size bound.
The short deficit records only the sum of local price drops. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

namespace Lot
variable {K : Subfield ℂ} (a : Lot K) (z : Plane)
    {x y : Plane} {S : Finset Plane}

def moved : Lot K where
  X := a.X
  L := a.L.map (· + z)
  z := a.z
  live := a.live

lemma moved_cover (sub : ∀ i ∈ a.L.supp, i + z ∈ S) :
    (a.moved z).L.supp ⊆ S := by
  change (a.L.map (· + z)).supp ⊆ S
  rw [Layout.supp_map]
  rintro _ ⟨i,hi,rfl⟩
  exact sub i hi

lemma edge_eq : (fun i => (Tensor.wire (Fin 2) ℤ i : K)) = Tensor.wire (Fin 2) K := by
  ext i
  simp [Tensor.wire]

def edge (K : Subfield ℂ) (x y : Plane) : Lot K where
  X := Fin 2 × Fin 2
  L := Layout.wire x y (Fin 2)
  z := Tensor.wire (Fin 2) ℤ
  live := by rw [edge_eq]; exact wire_ne_zero _

lemma edge_cover (K : Subfield ℂ) (hx : x ∈ S) (hy : y ∈ S) :
    (edge K x y).L.supp ⊆ S :=
  ((Layout.atom x (Fin 2)).supp_prod _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hx))
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hy)))

lemma edge_obj (K : Subfield ℂ) (x y : Plane) :
    (edge K x y).obj = segment K (x,y) := by
  change ticket _ (fun i => (Tensor.wire (Fin 2) ℤ i : K)) = _
  rw [edge_eq]
  rfl

lemma edge_mass (K : Subfield ℂ) (x y : Plane) : (edge K x y).mass = 2 := by
  change Charges.mass (Tensor.wire (Fin 2) ℤ) = 2
  norm_num [Charges.mass,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Fin.sum_univ_two,Tensor.wire]

variable [NumberField K] (d : Desk K) (Z : Kit K)

lemma pay_limit (sub : a.L.supp ⊆ d.S) :
    Under (d.requests Z) (fun u => a.pay u) (fun _ => log a.mass) := by
  have cap (v : d.s) : Under (d.requests Z)
      (fun u => u.P v a.obj - u.H a.obj) (fun _ => 0) := by
    intro _ hd
    filter_upwards [d.limited Z v a.L a.live (fun i => v.val.int_le_one _) hd] with u h
    rw [d.fixed_ticket _ sub _] at h
    rw [zero_add]
    exact sub_le_iff_le_add'.mpr h
  have bound := Under.total _ _ cap
  apply bound.amend
  intro u
  simp [pay,recorded]

def view {d : Desk K} {Z : Kit K} (u : d.PageData Z) :=
  recorded u.H (fun v => u.P v ∘ Desk.translate z) a.obj a.mass

lemma to_view : Under (d.requests Z) (fun u => (a.moved z).pay u) (fun u => a.view z u) := by
  have h (v : d.s) : Under (d.requests Z)
      (fun u => u.P v (Desk.translate z a.obj) - u.H (Desk.translate z a.obj))
      (fun u => u.P v (Desk.translate z a.obj) - u.H a.obj) := by
    intro _ hd
    filter_upwards [d.move Z a.obj z hd] with u e
    linarith only [(abs_le.mp e).1]
  exact (Under.total _ _ h).add (Under.refl _ (fun _ => log a.mass))

lemma from_view : Under (d.requests Z) (fun u => a.view z u) (fun u => (a.moved z).pay u) := by
  have h (v : d.s) : Under (d.requests Z)
      (fun u => u.P v (Desk.translate z a.obj) - u.H a.obj)
      (fun u => u.P v (Desk.translate z a.obj) - u.H (Desk.translate z a.obj)) := by
    intro _ hd
    filter_upwards [d.move Z a.obj z hd] with u e
    linarith only [(abs_le.mp e).2]
  exact (Under.total _ _ h).add (Under.refl _ (fun _ => log a.mass))

lemma gap_eq {d : Desk K} {Z : Kit K} (u : d.PageData Z) (x y : Plane) :
    (edge K x y).pay u = u.gap x y + log 2 := by
  simp [pay,edge_obj,edge_mass,Desk.PageData.gap,recorded]

lemma gap_limit (hx : x ∈ d.S) (hy : y ∈ d.S) :
    Under (d.requests Z) (fun u => u.gap x y) (fun _ => 0) := by
  apply ((edge K x y).pay_limit d Z (edge_cover K hx hy)).amend
  intro u
  simp [gap_eq,edge_mass]

lemma gap_view {d : Desk K} {Z : Kit K} (u : d.PageData Z) (x y : Plane) :
    ((edge K x y).moved z).pay u = u.gap (x+z) (y+z) + log 2 := by
  have eq : (edge K x y).moved z = edge K (x+z) (y+z) := by
    simp [moved,edge,Layout.wire,Layout.map_prod,Layout.map_atom]
  rw [eq,gap_eq]

end Lot
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
