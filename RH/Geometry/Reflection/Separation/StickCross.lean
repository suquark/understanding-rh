module
public import RH.Geometry.Reflection.Separation.StickRules
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology
open scoped Classical Pointwise
namespace ShortFit.Face
variable {K S : Type} [Field K] (p : Face K S)

/-- An admissible comparison on singleton menus chooses a tensor
in the finite union of the right sides. Read its price on the same row. -/
lemma allowed_row [Fintype S] :
    Certified.Kit.Local (allowedKit K) p.rows id where
  zero := p.ok.zero
  pos := p.ok.nonneg
  mul := p.ok.mul
  trade := by
    intro x hx t _ h
    obtain ⟨ht,tx⟩ := (show Menu.Allowed _ _ from h)
    filter_upwards [p.ok.tx hx tx] with u hit
    obtain ⟨y,hy,k⟩ := hit
    obtain ⟨i,hi,yi⟩ := (Menu.mem_sup' ht).mp hy
    exact ⟨i,hi,y,yi,k⟩

end ShortFit.Face
end
