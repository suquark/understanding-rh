-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.JHot
public import RH.Prices.Places.Sampling.JFactor
public import RH.Prices.Views.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At mesh n the hot reading and the lower bound on the old height
use the same integral tensor and the same finite row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
  {X : Type} [Finite X]

/-- An integral tensor at its original positions. No prime is
distinguished. The mass is measured on precisely these coefficients. -/
structure Column (K : Subfield ℂ) where
  X : Type
  finite : Finite X
  L : Layout Plane X
  T : X → K
  live : T ≠ 0
  z : X → ℤ
  cast : T = fun i => (z i : K)

attribute [instance] Column.finite
namespace Column
variable (A : Column K) (s : Finset Nat.Primes) (a : ℝ)
def sample (n : ℕ) := Obj.map (stepTo n)
    (ticket A.L A.T)

def task (n : ℕ) : Unified.Task K :=
  ⟨(s.image (placeOf (iso K)),Obj.map index (A.sample n),Charges.mass A.z),by
    let L := A.L
    let B := L.finite_supp.toFinset
    have sub : L.supp ⊆ B := fun _ h => L.finite_supp.mem_toFinset.mpr h
    refine ⟨B.image (stepTo n),A.X,A.finite,L.map (stepTo n),A.z,
      chart B n,support sub n,?_,?_,rfl⟩
    · rw [← A.cast]
      exact A.live
    · rw [← A.cast]
      exact as_grid (shown_grid n (ticket L A.T)), factor a n, factor_pos a n⟩

def localAt (p : ↥s) : Track K :=
  ⟨placeOf (iso K) p.val, A.task s a, fun _ => Finset.mem_image_of_mem _ p.prop⟩

theorem localAt_ok (p : ↥s) (ha : 0 < a) : (A.localAt s a p).At a :=
  ⟨fun n => (factor_bounds ha n).1,factor_limit ha⟩

def term (p : ↥s) (u : ℕ × Unified.Row K) :=
  a * u.2.P (A.task s a u.1) ((A.localAt s a p).current u.1) (A.sample u.1)

theorem same (n : ℕ) : (A.task s a n).target = A.sample n :=
  as_grid (shown_grid n (ticket A.L A.T))

def primes (n : ℕ) : ↥s ≃ ↥(A.task s a n).primes where
  toFun p := (A.localAt s a p).current n
  invFun v := ⟨v.val.resPrime,by
    have h : v.val ∈ s.image (placeOf (iso K)) := v.prop
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
    rw [←e]
    exact hp⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (placeOf_res (iso K) v.val)

variable (Z : Kit K)

open ExactPrice.Payments.WireSheet

/-- Write the same two tests using the original prime list, before any limit. -/
def Paid (n : ℕ) (u : Unified.Row K) : Prop :=
    s.card * (A.task s a n).hat u.H (A.sample n) ≤
      (∑ p : ↥s, u.P (A.task s a n) ((A.localAt s a p).current n) (A.sample n)) +
        log (Charges.mass A.z) ∧
    ∀ (p : ↥s) {x y : Plane}, inside n x → inside n y →
      |((A.task s a n).rate : ℝ) * Probe.rate (A.localAt s a p) (n,u) (Window.link K x y (Fin 2)) - dist x y * log 2| ≤
        6 * Watch.ε n

theorem paid (n : ℕ) (u : Unified.Row K) (h : Observed n u (A.task s a n)) :
    A.Paid s a n u := by
  obtain ⟨bound,links⟩ := h
  constructor
  · rw [A.same,← (A.primes s a n).sum_comp] at bound
    change 0 ≤ (∑ p : ↥s, (u.P (A.task s a n) ((A.localAt s a p).current n) (A.sample n) -
      (A.task s a n).hat u.H (A.sample n))) + log (Charges.mass A.z) at bound
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at bound
    linarith only [bound]
  · intro p x y hx hy
    exact links _ hx hy

theorem at_level (n : ℕ) : ∀ᶠ u in plus Z, A.Paid s a n u :=
  (observed Z (iso K) n (A.task s a n)).mono fun u h => A.paid s a n u h

/-- The original column is bounded before choosing the mesh. The loss
from multiplying its height by a/((task n).rate) then tends to zero. -/
theorem recover (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in series Z, u.2.H (ticket A.L A.T) ≤
        a * (A.task s a u.1).hat u.2.H (A.sample u.1) + δ := by
  let x := Live.of A.L A.T A.live
  obtain ⟨C,cap⟩ := (TrivialFamily.column Z).bounds.bounded x
  change ∀ᶠ u in plus Z, u.H (ticket A.L A.T) ≤ C at cap
  let R := fun n => a / (factor a n : ℝ)
  have ratio : Tendsto R atTop (𝓝 1) := by
    have c : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    simpa only [div_self ha.ne'] using! c.div (factor_limit ha) ha.ne'
  have loss : Tendsto (fun n => (1 - R n)*C) atTop (𝓝 0) := by
    simpa using ((ratio.const_sub 1).mul_const C)
  obtain ⟨b,hb⟩ := (ε_zero.eventually (gt_mem_nhds (half_pos hd))).exists
  apply (level Z).mpr
  filter_upwards [eventually_ge_atTop (MeshBudget.depth (Nat.card A.X) b),
    loss.eventually (ge_mem_nhds (half_pos hd))] with n hn small
  have cmp := move_grid Z A.L A.T A.live id (stepTo n) (n:=n) (fun i _ => mesh_near n i)
  filter_upwards [cmp,cap] with u h c
  rw [Layout.map_id] at h
  have close : u.H (ticket A.L A.T) ≤ u.H (A.sample n) + δ/2 :=
    h.trans (add_le_add le_rfl ((MeshBudget.cost hn).trans hb.le))
  have pos : 0 ≤ R n := (div_pos ha (A.task s a n).rate_real).le
  have le : R n ≤ 1 := (div_le_one (A.task s a n).rate_real).mpr (factor_bounds ha n).1
  have diff := (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr le)).trans small
  have bound := mul_le_mul_of_nonneg_left close pos
  have fee := mul_le_of_le_one_left (half_pos hd).le le
  change u.H (ticket A.L A.T) ≤ a * (u.H (A.sample n) / (factor a n : ℝ)) + δ
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  change _ ≤ R n * u.H (A.sample n) + δ
  linarith only [diff,bound,fee]

theorem pay (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in series Z, s.card * u.2.H (ticket A.L A.T) ≤
      (∑ p : ↥s, A.term s a p u) + a * (log (Charges.mass A.z)) + δ := by
  let D := (s.card:ℝ)+1
  have hp : 0 < D := by unfold D; positivity
  have cap : (s.card:ℝ)*(δ/D) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ D by unfold D; simp)
      (div_pos hd hp).le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have asked : ∀ᶠ u in series Z, s.card * (A.task s a u.1).hat u.2.H (A.sample u.1) ≤
      (∑ p : ↥s, u.2.P (A.task s a u.1) ((A.localAt s a p).current u.1) (A.sample u.1)) +
        log (Charges.mass A.z) :=
    (level Z).mpr (Eventually.of_forall fun n => (A.at_level s a Z n).mono fun _ h => h.1)
  filter_upwards [A.recover s a Z ha (div_pos hd hp),asked] with u h f
  simp only [term,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card),
    mul_le_mul_of_nonneg_left f ha.le,cap]

end Column
end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
