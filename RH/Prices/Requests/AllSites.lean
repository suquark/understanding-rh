module
public import RH.Prices.Requests.SlotRows

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K : Type} [Field K] {B : Kit K} {T : Obj K Plane} {b : ℝ}

/-- Include the original support and a common hub, even if the support is empty. -/
structure Sites (T : Obj K Plane) where
  P : Finset Plane
  order : Listing P
  hub : (0:Plane) ∈ P
  cover : T.supp ⊆ P

namespace Sites
def add (T : Obj K Plane) (S : Finset Plane) : Sites T where
  P := insert 0 (S ∪ T.finite_supp.toFinset)
  order := (Fintype.equivFin _).symm
  hub := Finset.mem_insert_self ..
  cover := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simpa using hx))

variable (d : Sites T)

abbrev SlotOf := Slot d.P
abbrev X := seat d.order
abbrev index := lookupAt d.order d.hub
abbrev lift := Obj.map d.index T
abbrev origin : d.SlotOf := d.index 0
instance : Nonempty d.SlotOf := ⟨d.origin⟩
lemma alive (nz : T ≠ 0) : d.lift ≠ 0 := by simpa using nz
lemma place : Obj.map d.X d.lift = T := seat_keep d.order d.hub T d.cover
lemma site {x : Plane} (h : x ∈ d.P) : d.X (d.index x) = x := seat_fixed d.order d.hub h
lemma subset (T : Obj K Plane) (S : Finset Plane) : S ⊆ (add T S).P :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

end Sites

abbrev root (T : Obj K Plane) := Sites.add T ∅
def cap (T : Obj K Plane) : ℝ :=
  let d := root T
  (coinBits d.lift:ℝ) * ∑ i, dist (d.X i) (d.X d.origin)

/-- The original positions and a finite proof of a price lower bound. -/
structure Card (B : Kit K) (T : Obj K Plane) where
  d : Sites T
  a : LowerTest K d.SlotOf
  ok : Eligible B d.X d.lift a

abbrev Card.value (t : Card B T) : ℝ := t.a.value

end Certified.Kit.LocalSheet
