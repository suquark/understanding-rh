module
public import RH.Bounds.Demand.GridLaw
public import Mathlib.Data.Fintype.Pi

/-! A tensor is a finite list of entries. At each listed site every
entry has a color. Matching colors mean matching local coordinates.
Mapping two sites to the same point retains the pair of colors. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace Certified
open Watch

def ColorLaw {m n : ℕ} (a : Fin m → Fin n → ℕ) : Prop :=
  (∀ x y, (∀ i, a i x = a i y) → x = y) ∧
  (∀ _ : Fin n, ∀ f : Fin m → Fin n, ∃ x, ∀ i, a i x = a i (f i))

instance colorDecision {m n : ℕ} (a : Fin m → Fin n → ℕ) : Decidable (ColorLaw a) := by
  unfold ColorLaw
  infer_instance

structure RawCode where
  n : ℕ
  m : ℕ
  site : Fin m → Grid
  color : Fin m → Fin n → ℕ
  coeff : Fin n → ℚ
  ok : ColorLaw color

namespace RawCode
variable {K : Type} [Field K] (c : RawCode)
def base : Layout (Fin c.m) (Fin c.n) where
  rel i x y := c.color i x = c.color i y
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate := c.ok.1 _ _
  glue := c.ok.2

noncomputable def layout : Layout Grid (Fin c.n) := c.base.map c.site
def tensor (w : ℚ ≃+* K) : Fin c.n → K := w ∘ c.coeff
noncomputable def raw (w : ℚ ≃+* K) : Raw K Grid := Raw.of c.layout (c.tensor w)
noncomputable def obj (w : ℚ ≃+* K) : GridObj K := (c.raw w).obj

def sameAt (s : Grid) (x y : Fin c.n) : Prop :=
  ∀ i, c.site i = s → c.color i x = c.color i y
instance sameDecision (s : Grid) (x y : Fin c.n) : Decidable (c.sameAt s x y) := by
  unfold sameAt
  infer_instance

theorem sameAt_iff (s : Grid) (x y : Fin c.n) :
    c.sameAt s x y ↔ c.layout.rel s x y := Iff.rfl

end RawCode
end Certified
