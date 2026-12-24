-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Grading.FromGlobal
public import RH.Prices.Places.Sampling.VGrid
public import RH.Bounds.Demand.GridBudget
public import RH.Bounds.Demand.SelectedPrice
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (v : Track K)

lemma unit_rate (a : K) (ha : a ≠ 0) :
    ∀ᶠ z in series Z, rate v z (PriceDescent.scalar Plane ha) = log (v.val.abv a) := by
  let L := Layout.subsingle Plane Unit
  let T : Unit → K := fun _ => 1
  have hn : T ≠ 0 := Function.ne_iff.mpr ⟨(),one_ne_zero⟩
  have e : a • T = fun _ => a := by ext; simp [T]
  apply (level Z).mpr
  apply Eventually.of_forall
  intro n
  have fixed (U : Unit → K) : Obj.map snap (ticket (L.map (stepTo n)) U) =
      ticket (L.map (stepTo n)) U := shown_grid n (ticket L U)
  have test := hot Z (v.task n) (v.current n) ⟨∅,by simp [RationalSites],
      .scalar (L.map (stepTo n)) T a hn ha _ rfl⟩ (by simp only [hits,LocalTest.map,fixed])
  have one : ticket (L.map (stepTo n)) T = 1 := map_one (Obj.map (K:=↥K) (stepTo n))
  filter_upwards [test.filter_mono (plus_le Z),(zero Z (v.task n) (v.current n)).filter_mono (plus_le Z)] with u h h0
  simp only [LocalTest.loss,abs_nonpos_iff,sub_eq_zero,e,one,h0,add_zero] at h
  rw [v.val.abv_eq_step ha,log_zpow]
  exact h

lemma near_at {X : Type} [Finite X] (L : Layout Plane X) {T : X → K} (ht : T ≠ 0)
    (b n : ℕ) (hn : MeshBudget.depth (Nat.card X) b ≤ n) :
    ∀ᶠ u in plus Z, u.H (Obj.map (stepTo n) (ticket L T)) ≤
      u.H (ticket L T) + ε b := by
  filter_upwards [move_grid Z L T ht (stepTo n) id (n:=n)
    (fun i _ => (dist_comm ..).le.trans (mesh_near n i))] with u h
  rw [Layout.map_id] at h
  exact h.trans (add_le_add le_rfl (MeshBudget.cost hn))

lemma near (x : Live K Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, z.2.H (Obj.map (stepTo z.1) x.val) ≤ z.2.H x.val + δ := by
  obtain ⟨r,ht,rfl⟩ := Live.exists_raw x
  obtain ⟨b,hb⟩ := (ε_zero.eventually (gt_mem_nhds hd)).exists
  apply (level Z).mpr
  filter_upwards [eventually_ge_atTop (MeshBudget.depth (Nat.card r.X) b)] with n hn
  filter_upwards [near_at Z r.lay ht b n hn] with u h
  exact h.trans (add_le_add le_rfl (le_of_lt hb))

lemma ceiling {a : ℝ} (ha : 0 < a) (hv : v.At a) (x : Live K Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, reading v a z x ≤ z.2.H x.val + δ + a * Live.lower v.val.abv x := by
  apply (level Z).mpr
  obtain ⟨r,ht,rfl⟩ := Live.exists_raw x
  let x := Live.of r.lay r.val ht
  let s := r.lay.finite_supp.toFinset
  have sub : r.lay.supp ⊆ s := fun _ k => r.lay.finite_supp.mem_toFinset.mpr k
  have lim (i : r.X) (ok : r.val i ≠ 0) : log (v.val.abv (r.val i)) ≤ Live.lower v.val.abv x := by
    have a := entry_le_logSup v.val.abv r.val i
    rw [logBot_of_ne_zero (v.val.abv.ne_zero ok),← Live.lower_of _ r.lay r.val ht] at a
    exact WithBot.coe_le_coe.mp a
  filter_upwards [(level Z).mp (near Z x hd)] with n hn
  have cap := SmallTests.upper Z (v.current n) (chart s n) (support sub n) ht lim
  let Y := ticket (r.lay.map (stepTo n)) r.val
  filter_upwards [hn,cap.filter_mono (plus_le Z),global_nn Z Y] with u h q z
  have t := mul_le_mul_of_nonneg_left q ha.le
  rw [mul_add] at t
  exact t.trans (add_le_add ((paid_hat (hv.le n) z).trans h) le_rfl)

lemma limited {a : ℝ} (ha : 0 < a) (hv : v.At a) (x : Live K Plane) :
    ∃ C : ℝ, ∀ᶠ z in series Z, reading v a z x ≤ C := by
  obtain ⟨C,oldPrice⟩ := (TrivialFamily.column Z).bounds.bounded x
  change ∀ᶠ u in plus Z, u.H x.val ≤ C at oldPrice
  refine ⟨C + 1 + a * Live.lower v.val.abv x,?_⟩
  rw [← forget Z,eventually_map] at oldPrice
  filter_upwards [ceiling Z v ha hv x zero_lt_one,oldPrice] with z h₁ h₂
  exact h₁.trans (add_le_add_left (add_le_add_left h₂ _) _)

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
