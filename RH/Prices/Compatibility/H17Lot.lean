module
public import RH.Prices.Compatibility.H17Under

/-! Combining integer arrays into one panel target. The mass is the
sum of squares of the integer entries. It multiplies exactly. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Filter
open Setting Real
open scoped Classical

structure Lot (K : Subfield ℂ) where
  X : Type
  [fin : Finite X]
  L : Layout Plane X
  z : X → ℤ
  live : (fun x => (z x : K)) ≠ 0

attribute [instance] Lot.fin

namespace Lot
variable {K : Subfield ℂ} (a b : Lot K)

def obj := ticket a.L (fun x => (a.z x : K))
def mass := Charges.mass a.z

lemma live_obj : a.obj ≠ 0 := Raw.obj_ne.mpr a.live

lemma positive : 0 < a.mass := by
  let := Fintype.ofFinite a.X
  obtain ⟨i,hi⟩ := Function.ne_iff.mp a.live
  have nz : a.z i ≠ 0 := by
    intro h
    simp [h] at hi
  rw [mass,Charges.mass,finsum_eq_sum_of_fintype]
  exact (pow_pos (Int.natAbs_pos.mpr nz) 2).trans_le
    (Finset.single_le_sum (f:=fun i => (a.z i).natAbs^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

def unit : Lot K where
  X := Unit
  L := Layout.subsingle Plane Unit
  z := fun _ => 1
  live := by intro h; simpa using congrFun h ()

def pair : Lot K where
  X := a.X × b.X
  L := a.L.prod b.L
  z := fun i => a.z i.1*b.z i.2
  live := by
    simp only [Int.cast_mul]
    exact tmul_ne_zero a.live b.live

lemma pair_obj : (a.pair b).obj = a.obj*b.obj := by
  simp only [obj,pair,Int.cast_mul]
  rfl

lemma pair_mass : (a.pair b).mass = a.mass*b.mass := by
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite b.X
  simp only [mass,pair,Charges.mass,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,
    Int.natAbs_mul,mul_pow,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

variable [NumberField K] (d : Desk K) (Z : Kit K)

def pay {d : Desk K} {Z : Kit K} (u : d.PageData Z) :=
  recorded u.H u.P a.obj a.mass

lemma pay_pair : Under (d.requests Z) (fun u => (a.pair b).pay u)
    (fun u => a.pay u+b.pay u) := by
  have bound := Under.total
    (fun v : d.s => fun u : d.PageData Z => u.P v (a.obj*b.obj))
    (fun v => fun u => u.P v a.obj + u.P v b.obj)
    (F:=d.requests Z) (fun v _ hd => (d.product Z v _ _ a.live_obj b.live_obj hd).mono
      fun u h => sub_le_iff_le_add'.mp (abs_le.mp h).2)
  apply bound.amend_after
  filter_upwards [d.need_fee Z (Watch.paper_mul Z a.live_obj b.live_obj)] with u mul
  have h : u.H (a.obj*b.obj) = u.H a.obj + u.H b.obj := by
    rw [Desk.PageData.H,mul,add_mul]
    rfl
  simp only [pay,recorded,pair_obj,pair_mass,Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr a.positive.ne') (Nat.cast_ne_zero.mpr b.positive.ne'),
    h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma pay_unit : Under (d.requests Z) (fun u => (unit (K:=K)).pay u) (fun _ => 0) := by
  have bound := Under.total (fun v : d.s => fun u : d.PageData Z => u.P v 1)
    (fun _ _ => 0) (F:=d.requests Z) (fun v _ hd => (d.normalized Z v hd).mono
      fun u h => by simpa only [zero_add] using (abs_le.mp h).2)
  apply bound.amend_after
  filter_upwards [d.need_fee Z (Watch.paper_one Z)] with u cost
  have one : (unit (K:=K)).obj = 1 := by simp only [unit,obj,Int.cast_one]; rfl
  have m : (unit (K:=K)).mass = 1 := by simp [mass,unit,Charges.mass,finsum_eq_sum_of_fintype]
  have free : u.H 1 = 0 := by
    rw [Desk.PageData.H,cost,zero_mul]
  simp [pay,recorded,one,m,free]

theorem gather {I : Type} (J : Finset I) (l : I → Lot K) (S : Finset Plane)
    (cover : ∀ i ∈ J, (l i).L.supp ⊆ S) :
    ∃ t : Lot K, t.L.supp ⊆ S ∧ ∀ (d : Desk K) (Z : Kit K),
      Under (d.requests Z) (fun u => t.pay u) (fun u => ∑ i ∈ J, (l i).pay u) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨unit,?_,fun d Z => ?_⟩
    · rintro i ⟨x,y,ne⟩
      exact (ne trivial).elim
    simp only [Finset.sum_empty]
    exact pay_unit d Z
  | @insert i J m ih =>
    obtain ⟨b,hb,h⟩ := ih fun j hj => cover j (Finset.mem_insert_of_mem hj)
    refine ⟨(l i).pair b,((l i).L.supp_prod b.L).trans
      (Set.union_subset (cover i (Finset.mem_insert_self ..)) hb),fun d Z => ?_⟩
    simp only [Finset.sum_insert m]
    exact ((l i).pay_pair b d Z).trans ((Under.refl _ _).add (h d Z))

end Lot
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
