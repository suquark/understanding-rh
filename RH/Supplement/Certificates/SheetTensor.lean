module
public import RH.Supplement.Certificates.Tables.SheetKernel
public import RH.Supplement.Certificates.Sheet.SheetRows

/-! A contraction input consists of its single matrix, not a
factorization witness. The test also checks the image and checks
integrality of the full matrix rather than of the individual factors. -/
@[expose]public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
namespace Certified.RationalRead.Slice

variable (x y : RawCode) (c : Matrix x y) (p : ℕ)

theorem exact_iff :
    (extract x y c).entry = c ↔ (x.layout.prod y.layout).Pure c := by
  refine ⟨fun h => ?_,recovered x y c⟩
  have a := (extract x y c).pure (RingEquiv.refl ℚ) x.layout y.layout (rel x) (rel y)
    (rel_iff _) (rel_iff _) (localOK x y c)
  rwa [h,show (RingEquiv.refl ℚ) ∘ c = c from rfl] at a

def check : Bool := decide ((extract x y c).entry = c) &&
  (PrimeRule.kernel x y (extract x y c)).check p

theorem accepts :
    check x y c p = true ↔
      live x.coeff = true ∧ live y.coeff = true ∧ (x.layout.prod y.layout).Pure c ∧
      (∀ a, small p (c a) = true) ∧ ∀ j, y.coeff j = ∑ i, x.coeff i * c (i,j) := by
  simp only [check,PrimeRule.check,Kernel.test,Kernel.check,localOK,
    Kernel.safe,Bool.and_eq_true,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨e,⟨a,b⟩,h,t⟩
    rw [e] at h t
    exact ⟨a,b,(exact_iff x y c).mp e,t,h⟩
  rintro ⟨a,b,pure,t,h⟩
  rw [(exact_iff x y c).mpr pure]
  exact ⟨rfl,⟨a,b⟩,h,t⟩

end Certified.RationalRead.Slice
end
