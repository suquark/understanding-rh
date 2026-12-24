module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Program.FusionLocal
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Tensor.Layout.Geometry
public import RH.Tensor.Layout.Defs
public import RH.Tensor.Cost.Sums

/-! The width excess after adding the two far endpoints. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap
open scoped Classical RealInnerProductSpace

variable {s t : Finset Plane}

/-- Once the segment [a-z,a+z] is present, each x can add at most the
increment of the triangle based on this segment. -/
private lemma smaller_increment (x : Plane) (hs : s.Nonempty) (hst : s ⊆ t) :
    width (insert x t) - width t ≤ width (insert x s) - width s := by
  have ht := hs.mono hst
  refine ((planar _).sub (planar _)).compare ((planar _).sub (planar _)) fun g => ?_
  have h : support s g ≤ support t g := by
    rw [support,dite_eq_left hs]
    exact Finset.sup'_le _ _ (fun i hi => le_support (hst hi) g)
  simp only [ins hs, ins ht]
  grind

private lemma triangle_excess (a z x : Plane) :
    2*‖z‖ * (width {x,a-z,a+z} - width {a-z,a+z}) ≤ ‖x-a‖^2 := by
  rw [Cap.width_triangle,width_pair,perim3,dist_comm (a+z) x,dist_eq_norm,
    dist_eq_norm,dist_eq_norm, show x-(a-z)=x-a+z by abel,
    show x-(a+z)=x-a-z by abel,show a-z-(a+z)= -((2:ℝ) • z) by rw [two_smul]; abel,
    norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith only [norm_add_sq_real (x-a) z,norm_sub_sq_real (x-a) z,
    sq_nonneg (‖x-a+z‖-‖z‖),sq_nonneg (‖x-a-z‖-‖z‖)]

private lemma finite_excess (s : Finset Plane) (a z : Plane) :
    2*‖z‖ * (width (insert (a-z) (insert (a+z) s)) - dist (a-z) (a+z)) ≤
      ∑ x ∈ s, ‖x-a‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp [width_pair]
  | @insert x s hx ih =>
    have h : ({a-z,a+z} : Finset Plane) ⊆ insert (a-z) (insert (a+z) s) := by simp
    have he := smaller_increment x (by simp) h
    rw [Finset.sum_insert hx, Finset.insert_comm (a+z) x, Finset.insert_comm (a-z) x]
    linear_combination ih + triangle_excess a z x + 2*‖z‖ * he

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
