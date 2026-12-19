module
public import RH.Prices.Places.Sampling.JHot
public import RH.Prices.Views.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At mesh n the hot reading and the lower bound on the old height
use the same integral tensor and the same finite row. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
  {X : Type} [Finite X]

/-- An integral tensor, before changing its positions. No prime is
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
    (ticket (A.L.map (a⁻¹ • ·)) A.T)

def task (n : ℕ) : Unified.Task K :=
  ⟨(s.image (placeOf (iso K)),Obj.map index (A.sample a n),Charges.mass A.z),by
    let L := A.L.map (a⁻¹ • ·)
    let B := L.finite_supp.toFinset
    have sub : L.supp ⊆ B := fun _ h => L.finite_supp.mem_toFinset.mpr h
    refine ⟨B.image (stepTo n),A.X,A.finite,L.map (stepTo n),A.z,
      chart B n,support sub n,?_,?_,rfl⟩
    · rw [← A.cast]
      exact A.live
    · rw [← A.cast]
      exact as_grid (shown_grid n (ticket L A.T))⟩

def localAt (p : ↥s) : Track K :=
  ⟨placeOf (iso K) p.val, A.task s a, fun _ => Finset.mem_image_of_mem _ p.prop⟩

def term (p : ↥s) (u : ℕ × Unified.Row K) :=
  a * u.2.P (A.task s a u.1) ((A.localAt s a p).current u.1) (A.sample a u.1)

theorem same (n : ℕ) : (A.task s a n).target = A.sample a n :=
  as_grid (shown_grid n (ticket (A.L.map (a⁻¹ • ·)) A.T))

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
    s.card * u.H (A.sample a n) ≤
      (∑ p : ↥s, u.P (A.task s a n) ((A.localAt s a p).current n) (A.sample a n)) +
        log (Charges.mass A.z) / 2 ∧
    ∀ (p : ↥s) {x y : Plane}, inside n x → inside n y →
      |Probe.rate (A.localAt s a p) (n,u) (Window.link K x y (Fin 3)) - dist x y * log 3| ≤
        6 * Watch.ε n

theorem paid (n : ℕ) (u : Unified.Row K) (h : Observed n u (A.task s a n)) :
    A.Paid s a n u := by
  obtain ⟨bound,links⟩ := h
  constructor
  · rw [A.same,← (A.primes s a n).sum_comp] at bound
    change 0 ≤ (∑ p : ↥s, (u.P (A.task s a n) ((A.localAt s a p).current n) (A.sample a n) -
      u.H (A.sample a n))) + log (Charges.mass A.z) / 2 at bound
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at bound
    linarith only [bound]
  · intro p x y hx hy
    exact links _ hx hy

theorem at_level (n : ℕ) : ∀ᶠ u in plus Z, A.Paid s a n u :=
  (observed Z (iso K) n (A.task s a n)).mono fun u h => A.paid s a n u h

omit [PrimeBase K] in
/-- Dilation is a linear combination with second coefficient zero. -/
theorem ray (x : Obj K Plane) (ha : 0 ≤ a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in plus Z, u.H (Obj.map (a • ·) x) ≤ a * u.H x + δ := by
  have h := (issued Z).eventually (trial_blend Z x id id ha (le_refl 0) hd)
  simp only [zero_smul,add_zero,Obj.map_id,zero_mul] at h
  exact h

omit [PrimeBase K] in
theorem unscale (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in plus Z, u.H (ticket A.L A.T) ≤
      a * u.H (ticket (A.L.map (a⁻¹ • ·)) A.T) + δ := by
  have h := ray a Z (Obj.map (a⁻¹ • ·) (ticket A.L A.T)) ha.le hd
  rw [Obj.map_map,show ((a • ·) ∘ (a⁻¹ • ·) : Plane → Plane) = id from
    funext fun i => smul_inv_smul₀ ha.ne' i,Obj.map_id] at h
  exact h


omit [PrimeBase K] in
/-- The mesh loss is charged only after the degree and its support
are fixed. The selected mesh level is independent of the row. -/
theorem recover (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in series Z, u.2.H (ticket A.L A.T) ≤ a * u.2.H (A.sample a u.1) + δ := by
  let L := A.L.map (a⁻¹ • ·)
  let b := accuracy a (δ/2)
  have fee : a * ε b ≤ δ/2 := (mul_comm _ _).le.trans (accuracy_ok (half_pos hd))
  apply (level Z).mpr
  filter_upwards [eventually_ge_atTop (MeshBudget.depth (Nat.card A.X) b)] with n hn
  have cmp := move_grid Z L A.T A.live id (stepTo n) (n:=n) (fun i _ => mesh_near n i)
  filter_upwards [cmp,A.unscale a Z ha (half_pos hd)] with u h hu
  rw [Layout.map_id] at h
  have e : u.H (ticket L A.T) ≤ u.H (A.sample a n) + ε b :=
    h.trans (add_le_add le_rfl (MeshBudget.cost hn))
  have g := mul_le_mul_of_nonneg_left e ha.le
  change _ ≤ a * u.H (ticket L A.T) + δ/2 at hu
  change _ ≤ a * u.H (A.sample a n) + δ
  linarith only [hu,g,fee]

theorem pay (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in series Z, s.card * u.2.H (ticket A.L A.T) ≤
      (∑ p : ↥s, A.term s a p u) + a * (log (Charges.mass A.z) / 2) + δ := by
  let D := (s.card:ℝ)+1
  have hp : 0 < D := by unfold D; positivity
  have cap : (s.card:ℝ)*(δ/D) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ D by unfold D; simp)
      (div_pos hd hp).le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have asked : ∀ᶠ u in series Z, s.card * u.2.H (A.sample a u.1) ≤
      (∑ p : ↥s, u.2.P (A.task s a u.1) ((A.localAt s a p).current u.1) (A.sample a u.1)) +
        log (Charges.mass A.z) / 2 :=
    (level Z).mpr (Eventually.of_forall fun n => (A.at_level s a Z n).mono fun _ h => h.1)
  filter_upwards [A.recover a Z ha (div_pos hd hp),asked] with u h f
  simp only [term,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card),
    mul_le_mul_of_nonneg_left f ha.le,cap]


end Column
end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
