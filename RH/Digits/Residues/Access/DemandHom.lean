-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.JHeat
public import RH.Prices.Places.Correction.WApply
import Mathlib.Tactic.Module
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k S : Type} [Field k] {v : AbsoluteValue k ℝ}
    {W : Finset S → ℝ} {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k S → ℝ}

namespace Family

theorem convex {J Y : Type} [Finite Y]
    (r : Family G (trivAV k) (id : Plane → Plane)) (close : Patch.Settled G r.val)
    (L : Layout J Y) (T : Y → k) (ne : T ≠ 0) (p q : J → Plane)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ w in G, r.real (L.map ((1-t) • p + t • q)) T w ≤
      (1-t)*r.real (L.map p) T w + t*r.real (L.map q) T w := by
  let x (f : J → Plane) := Live.of (L.map f) T ne
  let rhs := (Patch.Line.mul (1-t) (.var (x p))).sub (.mul (-t) (.var (x q)))
  have a := close.le (f:=.var (x ((1-t) • p + t • q))) (g:=rhs) (by
    intro ε pos
    simpa only [r.on_live _ T ne,rhs,Patch.Line.val,neg_mul,sub_neg_eq_add,x] using
      r.convexWithin L T ne p q ht pos)
  simpa only [r.on_live _ T ne,rhs,Patch.Line.val,neg_mul,sub_neg_eq_add,x] using a

end Family

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
