module
public import RH.Prices.WireGrid.First.ShiftOffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Price the three kinds of sources after contraction. Their positive
allowances cover the fees of the existing per-letter programs. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.Shifts
open CubeMean
variable {K I ι : Type} [Field K]
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open WireTicket

lemma scaled (V : Obj K ι) (X g : ι → Plane) (z : Plane) {b s c δ : ℝ}
    (hb : 0 ≤ b) (hs : b < s) (hd : 0 < δ)
    (agree : ∀ i ∈ V.supp, g i = s⁻¹ • (z + b • X i)) :
    ∀ᶠ p in basic (allowedKit K),
      p (Obj.map X V) ≤ c → p (Obj.map g V) ≤ s⁻¹*(b*c+δ) := by
  have ps := hb.trans_lt hs
  by_cases h : V = 0
  · filter_upwards [(WireUpper.basic_sheet (WireUpper.allowed K)).zero] with p zero cap
    change p 0 = 0 at zero
    simp only [h,map_zero,zero] at cap ⊢
    exact mul_nonneg (inv_pos.mpr ps).le (add_nonneg (mul_nonneg hb cap) hd.le)
  have live : Obj.map X V ≠ 0 := (Obj.map_eq_zero ..).not.mpr h
  have eq : Obj.map g V = Obj.map (fun x => s⁻¹ • (z+b • x)) (Obj.map X V) := by
    rw [Obj.map_map]
    exact Obj.map_congr agree
  filter_upwards [shifted_bound _ live hb hs z (div_pos hd ps)] with p cheap cap
  rw [eq]
  refine cheap.trans ((add_le_add (mul_le_mul_of_nonneg_left cap (div_nonneg hb ps.le))
    le_rfl).trans_eq ?_)
  field_simp

namespace Ticket
variable [Fintype ι] [NumberField K] [TensorHeight.Rows K] {n : ℕ} {t : Ticket K ι I n}
  {X : ι → Plane} {f : I → Plane} {z : Slots ι n → Plane} {J : Type}

def Read (t : Ticket K ι I n) (g : I → J) (p : Obj K J → ℝ) (a : ℝ) : Prop :=
  (∀ q ∈ realFees t.Q, ∀ j i, p (Obj.map (g ∘ t.table.cell j i) q.1) ≤ a*(q.2+1)) ∧
  (∀ q ∈ t.Q, ∀ j i, p (Obj.map (g ∘ t.table.cell j i ∘ t.a) q.1) ≤
    a*(t.b*((q.2:ℝ)+t.τ/2))) ∧
  ∀ x y, distTable p (g x) (g y) ≤ a*((t.table.wire x y:ℝ)-t.r)

def shrinkSites (s : ℝ) (f : I → Plane) (i : I) := s⁻¹ • f i

lemma fixed_bits [Fintype I] (p : Placed X (t.r+1) t.table f z) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ w in basic (allowedKit K), ∀ x y, distTable w (shrinkSites s f x) (shrinkSites s f y)
      ≤ s⁻¹*((t.table.wire x y:ℝ)-t.r) := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  filter_upwards [WireUpper.basic_edge (allowedKit K) (shrinkSites s f x) (shrinkSites s f y)]
    with w hit
  rw [hit,shrinkSites,shrinkSites,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs),←dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hs).le
  have quote := p.quote x y
  push_cast at quote
  linarith only [quote]

set_option maxHeartbeats 600000 in
theorem fixed_read [Fintype I] (enl : Enlarged t X)
    (atSites : Placed X (t.r+1) t.table f z) {s : ℝ} (hs : (t.b:ℝ) < s) :
    ∀ᶠ w in basic (allowedKit K), Holds (realFees t.Q) (w ∘ Obj.map X) →
      t.Read (shrinkSites s f) w s⁻¹ := by
  have bp : 0 < (t.b:ℝ) := Nat.cast_pos.mpr t.scale
  have long : 1 < s := (Nat.one_le_cast.mpr t.scale).trans_lt hs
  have base (y : Obj K ι × ℝ) (j i : Slots ι n) :
      ∀ᶠ w in basic (allowedKit K), w (Obj.map X y.1) ≤ y.2 →
        w (Obj.map (shrinkSites s f ∘ t.table.cell j i) y.1) ≤ s⁻¹*(y.2+1) := by
    have good := scaled y.1 X (shrinkSites s f ∘ t.table.cell j i) (z i + z j)
      (c:=y.2) zero_le_one long zero_lt_one (by
        intro k _
        simp only [Function.comp_apply,shrinkSites,Chart.cell,atSites.actual,one_smul]
        rw [add_assoc,add_comm (X k)])
    simpa only [one_mul] using good
  have more (y) (hy : y ∈ t.Q) (j i : Slots ι n) :
      ∀ᶠ w in basic (allowedKit K), w (Obj.map X y.1) ≤ (y.2:ℝ) →
        w (Obj.map (shrinkSites s f ∘ t.table.cell j i ∘ t.a) y.1) ≤
          s⁻¹*(t.b*((y.2:ℝ)+t.τ/2)) := by
    have hp : 0 < (t.τ:ℝ) := Rat.cast_pos.mpr t.slack
    have good := scaled y.1 X (shrinkSites s f ∘ t.table.cell j i ∘ t.a) (z i + z j)
      (c:=(y.2:ℝ)) bp.le hs (mul_pos bp (half_pos hp)) (by
        intro k hk
        simp only [Function.comp_apply,shrinkSites,Chart.cell,atSites.actual,enl y hy k hk,expand]
        rw [add_assoc,add_comm ((t.b:ℝ) • X k)])
    rw [mul_add (t.b:ℝ)]
    exact good
  filter_upwards [fixed_bits atSites (bp.trans hs),
    (eventually_all_finset (realFees t.Q)).mpr fun y _ => eventually_all.mpr fun j =>
      eventually_all.mpr (base y j),
    (eventually_all_finset t.Q).mpr fun y hy => eventually_all.mpr fun j =>
      eventually_all.mpr (more y hy j)] with w bits small big holds
  exact ⟨fun y hy j i => small y hy j i (holds _ hy),
    fun y hy j i => big y hy j i (holds _ (realFees_mem.mpr hy)),bits⟩

end Ticket
end FiniteStock.Shifts
end
