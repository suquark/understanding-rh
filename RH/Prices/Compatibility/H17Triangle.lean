-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Compatibility.H17Lot

/-! A wire uses the 2 by 2 identity matrix. A pair of consecutive wires
contracts to one wire. Collinearity makes the corresponding cold costs
add exactly, once their three distances are requested. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

namespace Desk
variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    (v : d.s)

lemma pull {X Y W : Type} [Fintype X] [Finite Y] [Fintype W]
    {L : Layout Plane X} {M : Layout Plane Y} (N : Layout Plane W)
    {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0) (f : Y × W → X)
    (hf : (M.prod N).Local L f) (h : ∀ y, U y = ∑ z, T (f (y,z))) :
    Under (d.requests Z) (fun u => u.P v (ticket M U)) (fun u => u.P v (ticket L T)) := by
  intro _ hd
  apply d.integral Z v ht hu _ hd
  let D := (L.prod M).prod N
  have a : D.Local L (fun t => t.1.1) := fun _ _ _ h => h.1.1
  have b : D.Local L (fun t => f (t.1.2,t.2)) := fun i _ _ h => hf i ⟨h.1.2,h.2⟩
  refine Layout.ires_iff.mpr ⟨_,(Layout.pure_eq a b).contract,fun y => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [apply_ite (fun x : (⊥ : Subring K) => (x : K)),h]

lemma hot_edge (x y z : Plane) :
    Under (d.requests Z) (fun u => u.P v (segment K (x,z)))
      (fun u => u.P v (segment K (x,y)) + u.P v (segment K (y,z))) := by
  have ne (a b : Plane) : segment K (a,b) ≠ 0 := Raw.obj_ne.mpr (wire_ne_zero _)
  refine Under.trans (g:=fun u => u.P v (segment K (x,y) * segment K (y,z))) ?_
    (fun _ hd => (d.product Z v _ _ (ne x y) (ne y z) hd).mono
      fun _ h => sub_le_iff_le_add'.mp (abs_le.mp h).2)
  exact d.pull Z v (Layout.atom y (Fin 2)) (L:=(Layout.wire x y (Fin 2)).prod
    (Layout.wire y z (Fin 2))) (M:=Layout.wire x z (Fin 2))
    (tmul_ne_zero (wire_ne_zero _) (wire_ne_zero _))
    (wire_ne_zero _) (fun ((i,k),j) => ((i,j),(j,k)))
    (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩) (by simp [Tensor.wire])

lemma edge_fee (x y : Plane) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in d.requests Z, |u.H (segment K (x,y)) - dist x y / (d.rate:ℝ) * log (Nat.card (Fin 2))| ≤ ε := by
  filter_upwards [d.need_fee Z (Watch.paper_edge Z x y (Fin 2) (mul_pos he d.rate_pos_real))]
    with u ⟨p,hp,m⟩
  rw [PageData.H,hp,inUnits,div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,
    abs_div,abs_of_pos d.rate_pos_real,div_le_iff₀ d.rate_pos_real]
  exact m

def PageData.gap {d : Desk K} {Z : Kit K} (u : d.PageData Z) (x y : Plane) :=
  recorded u.H u.P (segment K (x,y)) 1

lemma triangle (x y z : Plane) (eq : dist x z = dist x y + dist y z) :
    Under (d.requests Z) (fun u => u.gap x z) (fun u => u.gap x y + u.gap y z) := by
  have local' (v : d.s) : Under (d.requests Z)
      (fun u => u.P v (segment K (x,z)) - u.H (segment K (x,z)))
      (fun u => (u.P v (segment K (x,y)) - u.H (segment K (x,y))) +
        (u.P v (segment K (y,z)) - u.H (segment K (y,z)))) := by
    intro δ hd
    have h : 0 < δ/4 := by positivity
    filter_upwards [d.hot_edge Z v x y z _ h,d.edge_fee Z x z h,d.edge_fee Z x y h,
      d.edge_fee Z y z h] with u w a b c
    rw [eq,add_div,add_mul] at a
    linarith only [w,(abs_le.mp a).1,(abs_le.mp b).2,(abs_le.mp c).2]
  have h := Under.total _ _ local'
  simpa only [PageData.gap,recorded,Finset.sum_add_distrib,Nat.cast_one,log_one,zero_div,add_zero] using h

lemma steps (x y : Plane) (n : ℕ) (hn : 0 < n) :
    Under (d.requests Z) (fun u => u.gap x (x+n • y))
      (fun u => ∑ i ∈ Finset.range n, u.gap (x+i • y) (x+(i+1) • y)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one,Finset.sum_singleton,zero_smul,add_zero,zero_add]
    exact Under.refl _ _
  | succ n _ ih =>
    simp only [Finset.sum_range_succ]
    refine (d.triangle Z x (x+n • y) (x+(n+1) • y) ?_).trans (ih.add (Under.refl _ _))
    rw [show x+(n+1) • y = x+n • y+y by rw [add_smul,one_smul,add_assoc]]
    rw [dist_self_add_right,dist_self_add_right,←show x+(n+1) • y = x+n • y+y by rw [add_smul,one_smul,add_assoc],dist_self_add_right]
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ, norm_smul,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _),Nat.cast_add,Nat.cast_one]
    ring

end Desk
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
