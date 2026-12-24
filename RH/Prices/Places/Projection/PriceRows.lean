-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Correction.WApply
public import RH.Prices.Places.Family.JHeat
import Mathlib.Tactic.Linarith

/-! Both the integral lifts and the rational residue tests first
give estimates to arbitrary precision. Correct their affine errors once
on the same finite set of entries. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open PriceDescent PriceDescent.Window Filter
open scoped Classical

variable {k : Type} [Field k] {Ω : Type*} {G : Filter Ω}
    {A : Ω → Live k Plane → ℝ}

lemma local_rows (G : Filter Ω) (A : Ω → Live k Plane → ℝ)
    (prod : ∀ x y {δ : ℝ}, 0 < δ → ∀ᶠ u in G, |A u (x*y) - (A u x + A u y)| ≤ δ)
    (mono : ∀ {x y}, PriceDescent.Kernel Plane (trivAV k) x y →
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ u in G, A u y ≤ A u x + δ)
    (plus : ∀ {x y z c}, SumRow k Flat.width x y z c →
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ u in G, A u x ≤ max (A u y) (A u z) + c + δ) :
    Local (closeRows G A) Flat.width (trivAV k) Prod.snd where
  mul x y := by
    refine (settled G A).addition (x*y) x y ?_
    intro δ hd
    have e := div_pos hd (show (0:ℝ) < 4 by norm_num)
    filter_upwards [over.eventually (prod x y e),close e] with z h a
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (a x),abs_le.mp (a y),abs_le.mp (a (x*y)),abs_le.mp h]
  kernel {x y} law := by
    refine (settled G A).le (f:=.var y) (g:=.var x) ?_
    intro δ hd
    have e := div_pos hd (show (0:ℝ) < 3 by norm_num)
    filter_upwards [over.eventually (mono law e),close e] with z h a
    change z.2 y ≤ z.2 x + δ
    linarith only [abs_le.mp (a x),abs_le.mp (a y),h]
  sum {x y z c} law {δ} hd := by
    have e := div_pos hd (show (0:ℝ) < 3 by norm_num)
    filter_upwards [over.eventually (plus law e),close e] with u h d
    have q : max (A u.1 y) (A u.1 z) ≤ max (u.2 y) (u.2 z) + δ/3 := by
      rw [← max_add_add_right]
      exact max_le_max (by linarith only [abs_le.mp (d y)]) (by linarith only [abs_le.mp (d z)])
    linarith only [h,q,abs_le.mp (d x)]

lemma same_price {x : Live k Plane} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, |A u x - c| ≤ δ) :
    ∀ᶠ z in closeRows G A, z.2 x = c := by
  refine (settled G A).coe x c ?_
  intro δ hd
  filter_upwards [over.eventually (h _ (half_pos hd)),close (half_pos hd)] with z a d
  exact (abs_sub_le _ _ _).trans ((add_le_add (d x) a).trans_eq (add_halves _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
