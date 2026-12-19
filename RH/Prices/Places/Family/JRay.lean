module
public import RH.Prices.Places.Family.JPlane
import Mathlib.Tactic.Linarith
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
namespace Family
variable (r : Family G v (id : Plane → Plane))
variable {J Y : Type} [Finite Y]

/-- At the single site, one maximal entry suffices. All other entries
are obtained from it by an integral scalar multiplication. -/
lemma collapsed_bound (L : Layout J Y) (T : Y → K) (nz : T ≠ 0)
    {c : ℝ} (h : ∀ i, v (T i) ≤ exp c) :
    ∀ᶠ w in G, r.real (L.map (0 : J → Plane)) T w ≤ c := by
  classical
  let A := Layout.subsingle Plane Unit
  let B := L.map (0 : J → Plane)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change T i ≠ 0 at hi
  let := Fintype.ofFinite Y
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun y => v (T y)) ⟨i,by simp⟩
  have pos : 0 < v (T j) := (v.pos hi).trans_le (hj i (Finset.mem_univ i))
  have ne : T j ≠ 0 := by intro e; simp [e] at pos
  let U : Unit → K := fun _ => T j
  have nu : U ≠ 0 := Function.ne_iff.mpr ⟨(),ne⟩
  have pure : (A.prod B).Pure (fun i => T i.2 / T j) := by
    apply Layout.At.pure (s:=0)
    intro i k e
    change (A.rel 0 i.1 k.1) ∧ B.rel 0 i.2 k.2 at e
    have e' := e.2
    change (L.map (fun _ => (0 : Plane))).rel 0 i.2 k.2 at e'
    rw [Layout.map_const] at e'
    exact congrArg (fun y => T y / T j) (e' rfl)
  have bound (q : Unit × Y) : v (T q.2 / T j) ≤ 1 := by
    rw [map_div₀,div_le_one pos]
    exact hj q.2 (Finset.mem_univ _)
  filter_upwards [r.laws.contract (T:=U) (U:=T) pure bound (by simp [U]; intro y; field_simp),
    r.laws.scalar (T j) ne] with w a b
  change r.val w (Live.of A U nu) = _ at b
  rw [read_of B nz,read_of A nu,b,WithBot.coe_le_coe] at a
  rw [r.on_live _ _ nz]
  exact a.trans ((Real.log_le_iff_le_exp pos).mpr (h j))

lemma collapsed (L : Layout J Y) (T : Y → K) (nz : T ≠ 0)
    (h : ∀ i, v (T i) ≤ 1) :
    ∀ᶠ w in G, r.real (L.map (0 : J → Plane)) T w ≤ 0 :=
  r.collapsed_bound L T nz (fun i => by rw [exp_zero]; exact h i)

lemma dilate_bound (L : Layout Plane Y) (T : Y → K) (nz : T ≠ 0)
    {c : ℝ} (h : ∀ i, v (T i) ≤ exp c) {a : ℝ} (ha : 0 < a) (le : a ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, r.real L T w ≤ a * r.real (L.map (a⁻¹ • ·)) T w + (1-a)*c + δ := by
  have e : (1-a) • (0 : Plane → Plane) + a • (a⁻¹ • · : Plane → Plane) = id := by
    funext x
    simp [Pi.smul_apply,smul_smul,ha.ne']
  filter_upwards [r.collapsed_bound L T nz h,r.convexWithin L T nz 0 (a⁻¹ • ·) ⟨ha.le,le⟩ hd] with u hz cv
  rw [e,Layout.map_id] at cv
  rw [add_comm _ ((1-a)*c)]
  exact cv.trans (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr le)) _) le_rfl)

lemma integral (L : Layout Plane Y) (T : Y → K) (nz : T ≠ 0)
    (h : ∀ i, v (T i) ≤ 1) {a : ℝ} (ha : 0 < a) (le : a ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, r.real L T w ≤ a * r.real (L.map (a⁻¹ • ·)) T w + δ := by
  simpa only [mul_zero,add_zero] using r.dilate_bound L T nz (c:=0)
    (fun i => by rw [exp_zero]; exact h i) ha le hd

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
