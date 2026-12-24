import RH.Geometry.Reflection.Lanes.ExplicitBase
import RH.Geometry.Reflection.Lanes.CommMatrix

/-! Each summand of the auxiliary array copies the lower label
to one endpoint. At the other endpoint the symbol none is fixed. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror
open scoped Classical
noncomputable section
namespace BinaryExplicit.Comm

def foot (Y : ℝ) : Plane := !₂[0,-Y]
abbrev Slots (X : Type) := Option X × Option X

def endpoints (E : ℝ) (X : Type) : Layout Plane (Slots X) :=
  Layout.wire (left E) (right E) (Option X)
def auxLayout (E Y : ℝ) (X : Type) := (Layout.atom (foot Y) X).prod (endpoints E X)
def goal (E Y : ℝ) (X : Type) [Fintype X] [DecidableEq X] :=
  (Raw.edge K (left E) (right E) (Half X)).obj * (Raw.edge K (foot Y) (E • tip) X).obj

variable {X : Type}
def toA (j : X) : Slots X := (some j, none)
def toB (j : X) : Slots X := (none, some j)
def arm (g : X → Slots X) (z : X × Slots X) : K := if g z.1 = z.2 then 1 else 0
def aux (E Y : ℝ) (X : Type) [Fintype X] :=
  (Raw.of (auxLayout E Y X) (arm toA + arm toB)).obj

theorem send [Fintype X] (E Y : ℝ) (U : Plane) (g : X → Slots X)
    (h : (Layout.atom U X).Local (endpoints E X) g) :
    (Raw.edge K (foot Y) U X).obj.Res (Raw.of (auxLayout E Y X) (arm g)).obj := by
  let L := Layout.wire (foot Y) U X
  let M := auxLayout E Y X
  have f : L.Local M (fun z => (z.1,g z.2)) := fun _ _ _ h' => ⟨h'.1,h _ h'.2⟩
  change L.Res (wire X K) M (arm g)
  refine (Layout.res_iff ..).mpr ⟨_, Layout.pure_eq (f.comp (L.local_fst M)) (L.local_snd M),?_⟩
  rintro ⟨j,a,b⟩
  simp only [wire,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun x _ hx => by simp [hx])]
  simp [arm]

theorem aux_supp (E Y : ℝ) (X : Type) :
    (auxLayout E Y X).supp ⊆ ↑(insert (foot Y) (axis E)) := by
  rintro p ⟨x,y,h⟩
  by_contra out
  simp only [axis,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  exact h (by simp [auxLayout,endpoints,Layout.wire,out.1,out.2.2.1,out.2.2.2])

end BinaryExplicit.Comm
