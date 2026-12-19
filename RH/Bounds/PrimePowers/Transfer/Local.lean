module
public import RH.Bounds.PrimePowers.Transfer.Wall
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Digits.Recovery.Depth.Engine
public import RH.Digits.Recovery.Circuits.Derived
public import RH.Digits.Labels.Polytope
public import RH.Digits.Recovery.Geometry.Support
import all RH.Digits.Recovery.Lower.Localize
public import RH.Digits.Recovery.Lower.Bank

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter OAI.NumberTheory.Transcendence.Tensor
abbrev RowSet (E R : Type) := Finset (Plane × (E → R))

variable {E F R : Type}

def Listed (S : RowSet E R) (K : Cell) (x : E → R) : Prop :=
  ∀ u ∈ K.vertices, (u,x) ∈ S

/-- Keep the proof for every row at the point where it is requested.
A larger list can add only rows justified in the same view. -/
def rowLists (V : View Plane E) (R : Type) : Filter (RowSet E R) := by
  classical
  exact Filter.map (fun L : Finset {z : Plane × (E → R) // V.center.Holds z.1 z.2} =>
    L.image Subtype.val) atTop

instance (V : View Plane E) (R : Type) : (rowLists V R).NeBot := by
  classical
  unfold rowLists
  infer_instance

theorem listValid (V : View Plane E) (R : Type) :
    ∀ᶠ S in rowLists V R, ∀ u x, (u,x) ∈ S → V.center.Holds u x := by
  classical
  rw [rowLists, Filter.eventually_map]
  refine .of_forall fun L u x hx => ?_
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp hx
  have h := a.property
  change a.val = (u,x) at eq
  rw [eq] at h
  exact h

theorem listRow {V : View Plane E} {u : Plane} {x : E → R} (h : V.center.Holds u x) :
    ∀ᶠ S in rowLists V R, (u,x) ∈ S := by
  classical
  rw [rowLists, Filter.eventually_map]
  let a : {z : Plane × (E → R) // V.center.Holds z.1 z.2} := ⟨(u,x),h⟩
  filter_upwards [eventually_ge_atTop ({a} : Finset _)] with L hL
  exact Finset.mem_image.mpr ⟨a, hL (by simp), rfl⟩

theorem listCell {V : View Plane E} (K : Cell) (x : E → R) (hx : V.center.HoldsOn K x) :
    ∀ᶠ S in rowLists V R, Listed S K x := by
  filter_upwards [eventually_all.mpr fun a : ↥K.vertices =>
    listRow (hx a (K.vertices_subset a.prop))] with S h
  exact fun u hu => h ⟨u,hu⟩

def restricts (f : F → E) (U : RowSet E R) (S : RowSet F R) : Prop :=
  ∀ z ∈ U, (z.1,z.2 ∘ f) ∈ S

lemma listPull {V : View Plane E} {W : View Plane F} (f : F → E)
    (hf : V.comap f ≤ W.center) {P : RowSet E R → Prop}
    (h : ∀ᶠ U in rowLists V R, P U) :
    ∀ᶠ S in rowLists W R, ∃ U, P U ∧ restricts f U S := by
  obtain ⟨U,v,hu⟩ := ((listValid V R).and h).exists
  filter_upwards [eventually_all.mpr fun a : ↥U =>
    listRow ((v a.val.1 a.val.2 a.prop).pull_center hf)] with S hs
  exact ⟨U,hu,fun a ha => hs ⟨a,ha⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
