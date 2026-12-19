module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Plane

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Cube Set Filter Topology
open scoped Classical
namespace OneTarget
noncomputable section

namespace Survey

def site (a : Fin 2 → ℚ) : Plane := WithLp.toLp 2 (fun i => (a i : ℝ))

lemma dense : DenseRange site := by
  have v : DenseRange (fun a : Fin 2 → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap (X:=fun _ : Fin 2 => ℚ) (Y:=fun _ => ℝ) (f:=fun _ => Rat.cast)
      (fun _ => Rat.denseRange_cast)
  let u := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  exact u.surjective.denseRange.comp v u.continuous

end Survey

/-- On an explicitly given finite set choose the point itself or the origin. -/
def onto (P : Finset Plane) (zero : (0:Plane) ∈ P) (a : Plane) : ↥P :=
  if h : a ∈ P then ⟨a,h⟩ else ⟨0,zero⟩

lemma fixed {P : Finset Plane} {a : Plane} (zero : (0:Plane) ∈ P) (ha : a ∈ P) :
    (onto P zero a).val = a := by simp [onto,ha]

end
end OneTarget
