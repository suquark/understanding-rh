module
public import RH.Geometry.Reflection.Length.MirrorBounds
public import RH.Geometry.Reflection.Pages.Gain

import RH.Digits.Recovery.Geometry.Support
import RH.Tactics.Pulse
import RH.Geometry.Width.Axis
import RH.Tensor.Layout.Geometry
import RH.Geometry.Integration.Width

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror Resonance
open ArcCost Flat.Cap
open scoped RealInnerProductSpace Classical
@[expose] public noncomputable section
namespace CheckGeo
variable {q : ℕ} (p : Params q)
/-- The origin is on the horizontal side. The triangle has sides
6E, 5E and 5E, where E is the scale of the controller. -/
lemma controlWidth : Flat.width p.Ssites = 8*p.extent := by
  let M : Plane := !₂[-(3*p.extent),0]
  let N : Plane := !₂[3*p.extent,0]
  let D : Plane := !₂[0,-(4*p.extent)]
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  have hor : dist M N = 6*p.extent := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), plane_norm_sq,
      show (M-N) 0 ^ 2 + (M-N) 1 ^ 2 = (6*p.extent)^2 by simp [M,N];ring,
      Real.sqrt_sq (by positivity : 0 ≤ 6*p.extent)]
  have right : dist N D = 5*p.extent := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), plane_norm_sq,
      show (N-D) 0 ^ 2 + (N-D) 1 ^ 2 = (5*p.extent)^2 by simp [N,D];ring,
      Real.sqrt_sq (by positivity : 0 ≤ 5*p.extent)]
  have left : dist D M = 5*p.extent := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), plane_norm_sq,
      show (D-M) 0 ^ 2 + (D-M) 1 ^ 2 = (5*p.extent)^2 by simp [D,M];ring,
      Real.sqrt_sq (by positivity : 0 ≤ 5*p.extent)]
  change Flat.width {M,N,D} = _
  rw [width_triangle,perim3,hor,right,left]
  ring

end CheckGeo
end

/-! The diagonal readings give the target exactly. Its strict margin absorbs changes of the finite readings. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Reflection.Mirror Resonance ExactSites Topology Real
namespace Budget
variable {q : ℕ} {u : Params q} {b : ℚ}

section
variable {Ω : Type*} {G : Filter Ω} [Fact q.Prime] (J : Ice G (ZMod q))

theorem charge_eq (x y : Grid) (k : ℕ) [NeZero k] :
    ∀ᶠ z in G, (charge q x y k).eval (J.val z ∘ PrimeTable.name) =
      dist (point x) (point y) * log k := by
  filter_upwards [J.channel (point x) (point y) (Fin k)] with z h
  change J.val z (Diagonal.labelColumn q ![x,y] k).name = _
  rw [Diagonal.identifies_edge _ _ _ (Equiv.refl _)]
  rw [Nat.card_fin] at h
  exact h

theorem triangle_eq (x y w : Grid) :
    ∀ᶠ z in G, (triangle q x y w).eval (J.val z ∘ PrimeTable.name) =
      Flat.width {point x,point y,point w} * log q := by
  filter_upwards [charge_eq J x y q,charge_eq J y w q,charge_eq J w x q] with z a b c
  rw [triangle,Lin.eval,Lin.eval,Lin.eval,a,b,c,Flat.Cap.width_triangle,perim3]
  push_cast
  ring

theorem permutations_eq (s : Fin 2 → Grid) (n : ℕ) :
    ∀ᶠ z in G, (permutations q s n).eval (J.val z ∘ PrimeTable.name) =
      dist (point (s 0)) (point (s 1)) * log n.factorial := by
  induction n with
  | zero => simp [permutations]
  | succ n ih =>
    filter_upwards [charge_eq J (s 0) (s 1) (n+1),ih] with z eq h
    rw [permutations,Lin.eval,eq,h,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),mul_add]

theorem quoted (e : (b:ℝ) = u.B) (n : ℕ) :
    ∀ᶠ z in G, (bid q n b).eval (J.val z ∘ PrimeTable.name) = target u n := by
  let v := triangleSites b
  filter_upwards [triangle_eq J (v 0) (v 1) (v 2),permutations_eq J (endsS b) n] with z a d
  have sc : dist (point (endsS b 0)) (point (endsS b 1)) = Flat.width u.Ssites := by
    have he : 0 ≤ 8*u.B^6000 := by have := u.B_pos;positivity
    change dist (ExactSites.point 0) (ExactSites.point ![8*b^6000,0]) = _
    simp only [point_zero,point_pair,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,
      Rat.cast_zero,e,CheckGeo.controlWidth,Params.extent]
    rw [dist_zero_left,← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
    simp [Real.sqrt_sq he]
  have st : ({point (v 0),point (v 1),point (v 2)} : Finset Plane) = mirrorTriangle u.T u.W := by
    change ({point ![-1,-1],point ![-b^5000*b^120,-b^5000],point ![b^5000,b^5000]} :
      Finset Plane) = _
    simp only [point_pair,Rat.cast_neg,Rat.cast_one,Rat.cast_pow,Rat.cast_mul,e]
    rfl
  rw [st] at a
  unfold v at a
  rw [sc] at d
  simp only [bid,Lin.eval,Lin.eval_minus,Lin.eval_log,a,d,target,mirrorPrice,
    Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_pow,e,Params.T]
  ring
end
theorem room (u : Params q) {n : ℕ} (hn : 0 < n) :
    target u n < reserve u n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q from u.q_ge)
  have ht : 0 < u.T := zero_lt_one.trans_le u.mirrorData.one_le
  unfold target reserve mirrorPrice
  apply add_lt_add_left
  refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (log_pos hq)) (by positivity)
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ (by positivity) ht]
  linarith only [ht]

theorem meets (u : Params q) (n : ℕ) :
    n * (log q * (mirrorRate - 5/u.T)) + (Flat.width u.Kinsites * (n * log q) +
      Flat.width u.Ssites * log n.factorial) ≤ target u n := by
  rw [← add_assoc]
  unfold target mirrorPrice
  apply add_le_add_left
  rw [show n * (log q * (mirrorRate - 5/u.T)) + Flat.width u.Kinsites * (n * log q) =
    n * (log q * (mirrorRate - 5/u.T + Flat.width u.Kinsites)) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)
  have f := PriceTriangle.floor u
  rw [show 1/(2*u.T) = (1/u.T)/2 by ring] at f
  rw [show 5/u.T = 5*(1/u.T) by ring]
  linarith only [f,one_div_pos.mpr u.T_pos]
end Budget
end ExactPrice.Residue.Room.Length
end
