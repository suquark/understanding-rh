module
public import RH.Prices.Places.Family.JMove
public import RH.Prices.Rules.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Heat
variable {a : ℝ} (uv : IsNonarchimedean v) (ha : 0 < a)

include uv ha in
theorem ultra : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rcases le_max_iff.mp (uv x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h ha.le)
  exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h ha.le)

def av : AbsoluteValue K ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _), ha.ne']
  add_le' _ _ := (ultra uv ha).add_le (fun _ => Real.rpow_nonneg (v.nonneg _) _)

lemma unheat {x : ℝ} (ht : 0 < a) (h : x ^ a ≤ 1) : x ≤ 1 :=
  le_of_not_gt fun hi => (Real.one_lt_rpow hi ht).not_ge h

lemma heated {x : K} (h : v x ≤ 1) : av uv ha x ≤ 1 :=
  Real.rpow_le_one (v.nonneg _) h ha.le

lemma log_av (x : K) : Real.log (av uv ha x) = a * Real.log (v x) := by
  change Real.log (v x ^ a) = _
  by_cases h : x = 0
  · simp [h,Real.zero_rpow ha.ne']
  exact Real.log_rpow (v.pos h) a

def send (f : Plane → Plane) (x : Live K Plane) : Live K Plane :=
  ⟨Obj.map f x.val,mem_nonZeroDivisors_iff_ne_zero.mpr fun e =>
    nonZeroDivisors.ne_zero x.property ((Obj.map_eq_zero ..).mp e)⟩

lemma mapped {Y : Type} [Finite Y] (f : Plane → Plane)
    (L : Layout Plane Y) {T : Y → K} (ne : T ≠ 0) :
    send f (Live.of L T ne) = Live.of (L.map f) T ne := rfl

include ha in
lemma width (s : Finset Plane) :
    Flat.width s = a * Flat.width (s.image (a⁻¹ • ·)) := by
  rw [Flat.width_image_smul s (inv_pos.mpr ha).le,mul_inv_cancel_left₀ ha.ne']

variable (r : Family G v (id : Plane → Plane))
def rate (a : ℝ) (u : Ω) (x : Live K Plane) := a * r.val u (send (a⁻¹ • ·) x)

lemma exact : Local G Flat.width (av uv ha) (rate r a) where
  mul x y := by
    have m : send (a⁻¹ • ·) (x*y) = send (a⁻¹ • ·) x * send (a⁻¹ • ·) y := by
      apply Subtype.ext
      exact map_mul (Obj.map _) _ _
    filter_upwards [r.exact.mul (send (a⁻¹ • ·) x) (send (a⁻¹ • ·) y)] with u e
    unfold rate
    rw [m,e,mul_add]
  kernel := by
    intro x y k
    obtain ⟨L,M,T,U,ht,hu,f,p,h,eq⟩ := k
    have g := p.map (a⁻¹ • ·)
    rw [Layout.map_prod] at g
    filter_upwards [r.exact.kernel (.intro _ _ _ _ ht hu f g
      (fun i => unheat ha (h i)) eq)] with w k
    exact mul_le_mul_of_nonneg_left k ha.le
  sum := by
    intro x y z c e δ hd
    obtain ⟨s,hs,L,sup,T,U,ht,hu,nz⟩ := e
    have sub : (L.map (a⁻¹ • ·)).supp ⊆ (s.image (a⁻¹ • ·) : Finset Plane) := by
      simpa using Set.image_mono (f := (a⁻¹ • ·)) sup
    filter_upwards [r.exact.sum (.intro _ (hs.image _) _ sub T U ht hu nz) (div_pos hd ha)] with u h
    have k := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_add,mul_max_of_nonneg _ _ ha.le,
      ←mul_assoc,←width ha s] at k
    exact k

end Heat
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
