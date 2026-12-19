import RH.Tensor.Wires.Broadcast
import RH.Geometry.Reflection.Geometry.OneFlag
import RH.Geometry.Reflection.Geometry.QuoteShape
import RH.Tensor.Wires.Blocks
import RH.Tensor.Cost.Labels
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open scoped Classical
noncomputable section

namespace FiniteMirror.Direct
variable {K S : Type} [Field K]

def project [DecidableEq S] {s : Finset S} (o : s) (x : S) : s :=
  if h : x ∈ s then ⟨x,h⟩ else o

end FiniteMirror.Direct

namespace FiniteMirror
variable {K I S : Type} [Field K]

/-- All indices can be read on the listed sites. Inclusion into the
ambient set of sites recovers the tensor. -/
def Placed (s : Finset S) (x : Obj K S) : Prop :=
  ∃ y : Obj K s, Obj.map Subtype.val y = x

namespace Placed
variable {s : Finset S} {x y : Obj K S}

lemma mul (hx : Placed s x) (hy : Placed s y) : Placed s (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,map_mul ..⟩

lemma pow (hx : Placed s x) (n : ℕ) : Placed s (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n,map_pow ..⟩

lemma names (x : Obj K I) (f : I → S) (hf : ∀ r, f r ∈ s) :
    Placed s (Obj.map f x) := by
  let g := fun r => (⟨f r,hf r⟩ : s)
  exact ⟨Obj.map g x,Obj.map_map ..⟩

lemma label [Finite I] (f : I → S) (X : Type) [Finite X] (hf : ∀ r, f r ∈ s) :
    Placed s (Raw.label K f X).obj := by
  let g := fun r => (⟨f r,hf r⟩ : s)
  refine ⟨(Raw.label K g X).obj,?_⟩
  rw [← Raw.map_obj, Raw.map_label]
  rfl

lemma edge (a b : S) (ha : a ∈ s) (hb : b ∈ s) :
    Placed s (Raw.edge K a b (Fin 2)).obj := by
  refine ⟨(Raw.edge K (⟨a,ha⟩ : s) ⟨b,hb⟩ (Fin 2)).obj,?_⟩
  rw [← Raw.map_obj, Raw.map_edge]

end Placed

end FiniteMirror
