module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Codes

/-! A finite 0/1 kernel is pure exactly when all sites can check their own
    bit, with one additional bit for the zero map. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical

variable {S X : Type} {L : Layout S X}
def bitZ (b : Bool) : ℤ := if b then 1 else 0

private def supportBit : ℤ →* ℤ where
  toFun x := if x = 0 then 0 else 1
  map_one' := by simp
  map_mul' x y := by by_cases h : x = 0 <;> by_cases g : y = 0 <;> simp [h,g]

def LocalBits (L : Layout S X) (k : X → ℤ) : Prop :=
  ∃ (s : Finset S) (b : Bool) (f : S → X → Bool),
    (∀ i, L.At i (f i)) ∧ ∀ x, k x = bitZ b * ∏ i ∈ s, bitZ (f i x)

lemma LocalBits.of_pure {k : X → ℤ} (h : L.Pure k)
    (hb : ∀ x, k x = 0 ∨ k x = 1) : LocalBits L k := by
  obtain ⟨s,c,f,hf,e⟩ := h
  let a (z : ℤ) : Bool := decide (z ≠ 0)
  have ha (z : ℤ) : bitZ (a z) = supportBit z := by
    by_cases hz : z = 0 <;> simp [a,bitZ,supportBit,hz]
  refine ⟨s,a c,fun i x => a (f i x),fun i x y eq => congrArg a (hf i x y eq),?_⟩
  intro x
  have h : k x = supportBit (k x) := by
    rcases hb x with g|g <;> simp [g,supportBit]
  calc
    _ = supportBit (k x) := h
    _ = _ := by simp only [e, map_mul, map_prod,ha]

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
