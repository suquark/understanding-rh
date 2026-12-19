module
public import RH.Bounds.Pullback.PullWire

/-! Pairing two lists of actual rows, then restricting to the diagonal,
implements the union of observations with two finite requests. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

namespace Array
variable {X Y : Type}
variable (a : Array X) (b : Array Y)

def pair : Array (X × Y) :=
  ⟨gridProduct a.c b.c, fun x => (pairIndex a.c b.c).symm (a.tag x.1,b.tag x.2)⟩

theorem pair_like (s : Grid) (x y : X × Y) :
    (a.pair b).like s x y ↔ a.like s x.1 y.1 ∧ b.like s x.2 y.2 := by
  let g := splitIndex a.c b.c
  constructor
  · intro h
    constructor
    · intro i e
      have q := h (g.symm (.inl i)) (by simpa [pair,gridProduct,g] using e)
      simpa [pair,gridProduct,pairColor,g] using q
    · intro i e
      have q := h (g.symm (.inr i)) (by simpa [pair,gridProduct,g] using e)
      simpa [pair,gridProduct,pairColor,g] using q
  · rintro ⟨h,l⟩ i
    obtain ⟨j,rfl⟩ := g.symm.surjective i
    cases j with
    | inl j => simpa [pair,gridProduct,pairColor,g] using h j
    | inr j => simpa [pair,gridProduct,pairColor,g] using l j

theorem pair_exact (ha : a.Exact) (hb : b.Exact) : (a.pair b).Exact where
  origin h :=
    let r := (a.pair_like b 0 ..).mp h
    Prod.ext (ha.origin r.1) (hb.origin r.2)
  active x := by simp [pair,gridProduct,tmul,ha.active,hb.active]
  support i nz := by
    change a.c.coeff (pairIndex a.c b.c i).1 * b.c.coeff (pairIndex a.c b.c i).2 ≠ 0 at nz
    obtain ⟨x,e⟩ := ha.support _ (left_ne_zero_of_mul nz)
    obtain ⟨y,h⟩ := hb.support _ (right_ne_zero_of_mul nz)
    exact ⟨(x,y), (Equiv.symm_apply_eq _).mpr (Prod.ext e h)⟩

theorem live_tag [Nonempty X] (ha : a.Exact) : live a.c.coeff = true := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simp only [live,decide_eq_true_eq]
  exact ⟨a.tag x, by rw [ha.active]; exact one_ne_zero⟩

open RationalOnly
theorem product_emitted [Nonempty X] [Nonempty Y] (ha : a.Exact) (hb : b.Exact) :
    (Request.mul a.c b.c).emit = some (.eq (.var (a.pair b).c) (.plus (.var a.c) (.var b.c))) := by
  simp only [Request.mul,Request.emit,a.live_tag ha,b.live_tag hb,Bool.and_self,ite_true]
  rfl

end Array

end ExactPrice.Pullback
end
