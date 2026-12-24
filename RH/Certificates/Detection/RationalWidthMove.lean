-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A row fixes each marked edge to within its rational mesh error.
For arbitrary endpoints, distance is continuous in both coordinates. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

theorem Request.quote {X : Type} (u : Fin 2 → Grid) (k d : ℕ) (c : X) (p : X → ℝ)
    (h : (Request.interval u k d c).holds 0 p) :
    |p c - dist (Survey.site (u 0)) (Survey.site (u 1)) * log k| ≤ Watch.ε d * log k := by
  obtain ⟨l,r,gap⟩ := Request.span_spec u d
  have nonneg := log_card_nonneg k
  simp only [Request.interval,Test.holds,Test.le_ok,Lin.eval,Lin.eval_log] at h
  rw [abs_le,← gap,sub_mul]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right l nonneg,
    mul_le_mul_of_nonneg_right r nonneg,h.1,h.2]

omit [NumberField K] in
theorem Request.marked {A : Type} [Finite A] (w : ℚ ≃+* K)
    {k : ℕ} (v : Fin k ≃ A) (t : Fin 2 → Grid) (d : ℕ) (p : Obj K Plane → ℝ)
    (h : (Request.markRow t k d).holds 0 (p ∘ RationalRead.seen w)) :
    |p (Raw.edge K (Survey.site (t 0)) (Survey.site (t 1)) A).obj -
      dist (Survey.site (t 0)) (Survey.site (t 1)) * log k| ≤ Watch.ε d * log k := by
  have e := Request.quote _ _ _ _ _ h
  rwa [Function.comp_apply,RationalRead.RawLabel.edge_eq w t v] at e

/-- For any choice of rows, the same finite interval test controls the
limiting distance. The field enters only in the choice of the column. -/
theorem wire_limit {U : Type*} {G : Filter U} {k : ℕ} (a b : Plane)
    (price : ℕ → U → ℝ) {δ : ℝ} (hd : 0 < δ)
    (tested : ∀ n, ∀ᶠ u in G, |price n u - dist (site n a) (site n b) * log k| ≤ Watch.ε n * log k) :
    ∀ᶠ n in atTop, ∀ᶠ u in G, |price n u - dist a b * log k| ≤ δ := by
  have lim : Tendsto (fun n => Watch.ε n * log k) atTop (𝓝 0) := by
    simpa only [zero_mul] using ε_zero.mul_const (log k)
  have shift := ((approaches a).dist (approaches b)).mul_const (log k)
  filter_upwards [lim.eventually (ge_mem_nhds (half_pos hd)),
    (Metric.tendsto_nhds.mp shift) _ (half_pos hd)] with n small close
  filter_upwards [tested n] with u fee
  rw [← Real.dist_eq] at fee ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add (fee.trans small) close.le).trans_eq
    (add_halves δ))

namespace Price
variable {G : Filter (Unified.Row K)} (h : Price G)
include h

theorem fixed_wire (a b : Plane) (ha : fixed a) (hb : fixed b) (A : Type) [Finite A] (d : ℕ) :
    ∀ᶠ u in G, |u.H (Raw.edge K a b A).obj - dist a b * log (Nat.card A)| ≤
      Watch.ε d * log (Nat.card A) := by
  let t : Fin 2 → Grid := ![index a,index b]
  have cmd : (Request.mark t (Nat.card A) d).emit = some (Request.markRow t (Nat.card A) d) := rfl
  filter_upwards [h.ask _ cmd] with u e
  have fee := Request.marked h.w (Finite.equivFin A).symm t d u.H e
  rw [show Survey.site (t 0) = a from ha,show Survey.site (t 1) = b from hb] at fee
  exact fee

theorem wire (a b : Plane) (A : Type) [Finite A] {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in G,
      |u.H (Obj.map (site n) (Raw.edge K a b A).obj) -
        dist a b * log (Nat.card A)| ≤ δ := by
  apply wire_limit (G:=G) (k:=Nat.card A) a b (fun n u => u.H (Obj.map (site n) (Raw.edge K a b A).obj)) hd
  intro n
  rw [← Raw.map_obj, Raw.map_edge]
  exact h.fixed_wire _ _ (grid_site n a) (grid_site n b) A n

end Price

end ExactPrice.RationalOnly
end
