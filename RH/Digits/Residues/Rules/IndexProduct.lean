module
public import RH.Digits.Residues.Rules.IndexWords

/-! The product has the Cartesian product layout and the entries of the outer product. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open RationalRead PriceDescent
variable {p : ℕ} [Fact p.Prime] (b c : PrimeTable p)

def pairValues : Fin (gridProduct b.code c.code).n → ZMod p := tmul b.entries c.entries ∘ pairIndex b.code c.code

theorem pair_nz : pairValues b c ≠ 0 := by
  have nb := Function.ne_iff.mp b.live
  have nc := Function.ne_iff.mp c.live
  obtain ⟨i,hi⟩ := nb
  obtain ⟨j,hj⟩ := nc
  intro eq
  let z := pairIndex b.code c.code
  have h := congrFun eq (z.symm (i,j))
  change b.entries (z (z.symm (i,j))).1 * c.entries (z (z.symm (i,j))).2 = 0 at h
  rw [Equiv.apply_symm_apply] at h
  exact mul_ne_zero hi hj h

def product : PrimeTable p := column (gridProduct b.code c.code) (pairValues b c) (pair_nz b c)

theorem product_ok : (product b c).name = b.name * c.name := by
  apply Subtype.ext
  change (product b c).name.val = b.name.val * c.name.val
  rw [product,column_ok (gridProduct b.code c.code) (pairValues b c) (pair_nz b c)]
  let x := b.code
  let y := c.code
  let e := pairIndex x y
  let g := splitIndex x y
  refine Raw.obj_eq.mpr (.inl ⟨e,?_,fun _ => rfl⟩)
  intro a i j hij
  change (∀ s : Grid, Survey.site s = a → ∀ r, (gridProduct x y).site r = s →
    pairColor x y r i = pairColor x y r j) at hij
  constructor
  · intro s hs r hr
    have ha : (gridProduct x y).site (g.symm (.inl r)) = s := by
      simpa [gridProduct,g] using hr
    have ans := hij s hs _ ha
    simp [pairColor,g] at ans
    exact ans
  · intro s hs r hr
    have ha : (gridProduct x y).site (g.symm (.inr r)) = s := by
      simpa [gridProduct,g] using hr
    have ans := hij s hs _ ha
    simp [pairColor,g] at ans
    exact ans

end ExactPrice.Residue.Room
end
