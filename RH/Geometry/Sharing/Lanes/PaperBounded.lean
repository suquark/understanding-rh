module
public import RH.Geometry.Sharing.Bounds.PaperCancel
@[expose] public noncomputable section
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {α β γ : Type} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
namespace Panel

theorem Bounded.zero : Bounded (0 : Panel G) := ⟨le_rfl,0,le_rfl⟩
theorem Bounded.add {X Y : Panel G} (hx : Bounded X) (hy : Bounded Y) :
    Bounded (X+Y) := by
  obtain ⟨x,a,h⟩ := hx
  obtain ⟨y,b,k⟩ := hy
  exact ⟨add_nonneg x y,a+b,by rw [value_add]; exact add_le_add h k⟩

theorem Bounded.lower {X Y : Panel G} (hy : Bounded Y) (hx : 0 ≤ X) (h : X ≤ Y) :
    Bounded X := by
  obtain ⟨_,a,k⟩ := hy
  exact ⟨hx,a,h.trans k⟩

end Panel
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
