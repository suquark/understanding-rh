module
public import RH.Digits.Recovery.Columns.Expansion
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open MvPolynomial Graded
open scoped Classical
namespace UniformDigits.BinomialRead.Columns

variable {L I : Type} [Fintype I]
    (V : View Plane L) (row : I → Pair) (p : I → Plane) (a : I → ℝ)
    (z : I → L → ZMod 2) (S : I → Prop)

def cutWeight (S : I → Prop) (w : I → ℝ) : Deg I I →+ ℝ where
  toFun e := Finsupp.weight w e.1 - Finsupp.weight w (e.2.filter S)
  map_zero' := by
    have hz : (0:Exp I).filter S = 0 := by ext; simp [Finsupp.filter_apply]
    simp [hz]
  map_add' _ _ := by
    rw [Prod.fst_add, Prod.snd_add,Finsupp.filter_add, map_add,map_add, add_sub_add_comm]

private theorem other (w : I → ℝ) (hw : ∀ i, ¬S i → w i = 0) (l : L) (d : Exp I) :
    let R := (table V row p a z).powers (outside S d) l
    IsFace w 0 R R := by
  intro R
  dsimp only [R]
  rw [applied]
  have hf (i : I) (_ : i ∈ Finset.univ) :
      IsFace w 0 ((valueAt z l i)^(outside S d i)) ((valueAt z l i)^(outside S d i)) := by
    by_cases hi : S i
    · simpa [outside,hi] using IsFace.one (K:=(ZMod 2)) w
    have h0 := IsFace.var (K:=(ZMod 2)) w i
    rw [hw i hi] at h0
    simpa [valueAt] using ((IsFace.const w (z i l)).add h0).pow (outside S d i)
  simpa using face_prod (b:=fun _ => 0) hf

private theorem factor (W : View Plane L) (c : I → ℝ) (y : I → L → ZMod 2)
    (hin : ∀ i, S i → y i = 0) (hout : ∀ i, ¬S i → y i = z i) (l : L) (d : Exp I) :
    (∏ i ∈ Finset.univ.filter S, X i ^ d i) *
      (table V row p a z).powers (outside S d) l = (table W row p c y).powers d l := by
  rw [applied,applied,Finset.prod_filter, ←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : S i
  · simp [valueAt, outside,h,hin i h]
  · simp [valueAt, outside,h,hout i h]

theorem leading (W : View Plane L) (c : I → ℝ) (y : I → L → ZMod 2)
    (hin : ∀ i, S i → y i = 0) (hout : ∀ i, ¬S i → y i = z i)
    (w : I → ℝ) (hw : ∀ i, ¬S i → w i = 0) (l : L) (e : Deg I I) (t : ℝ)
    (P : Poly I) (z₀ q : ZMod 2) (hh : ∀ m ∈ P.support, m.filter S = m)
    (hf : IsFace w (Finsupp.weight w (e.2.filter S)) (bind₁ (valueAt z l) P)
          (if z₀=q then ∏ i ∈ Finset.univ.filter S, X i ^ e.2 i else 0)) :
    OnFace (cutWeight S w e)
      (∑ᶠ d, ((table V row p a z).graded t).coeff l d * kernel S P d e)
      (if z₀=q then ((table W row p c y).graded t).coeff l e else 0) := by
  rw [convolution V row p a z S t l e P hh]
  have hs := hf.mul (other V row p a z S w hw l e.2)
  rw [add_zero, ite_mul, factor V row p a z S W c y hin hout,zero_mul] at hs
  by_cases h : z₀=q
  · rw [ite_eq_left h] at hs ⊢
    exact hs e.1
  rw [ite_eq_right h] at hs ⊢
  exact hs e.1

end UniformDigits.BinomialRead.Columns
end
