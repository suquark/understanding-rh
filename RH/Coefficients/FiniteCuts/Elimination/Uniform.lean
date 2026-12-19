module
public import RH.Coefficients.FiniteCuts.Elimination.Seeds

/-! Exclusion on a moving line implies exclusion in one strip, simultaneously
for every scale and every value of the unrestricted coordinate. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

variable {K : Set ℝ} {A : LimitSet}

theorem intervals (l r : ℝ) : Poly (fun t : ℝ => t ∈ Icc l r) := by
  apply ((Poly.atom (-LinearMap.id (R:=ℝ) (M:=ℝ),l)).both
    (Poly.atom (LinearMap.id, -r))).change
  intro t
  change (-t+l ≤ 0 ∧ t+-r ≤ 0) ↔ (l ≤ t ∧ t ≤ r)
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def clearOf (A : LimitSet) (K : Set ℝ) (s : Plane →ₗ[ℝ] ℝ) :=
  ∀ t ∈ K, ∀ z : Plane, s z = t → z ∉ A t

theorem uniform (m : Model A) {s : Plane →ₗ[ℝ] ℝ} (k : Poly (fun t => t ∈ K))
    (ok : clearOf A K s) :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 ≤ e → e < d →
      ∀ t ∈ K, ∀ z : Plane, |s z - t| ≤ e → z ∉ sectionAt m.P (e,t) := by
  let u := s.comp pointMap - scaleMap
  have w : Poly (fun q : Frame => |s q.2 - q.1.2| ≤ q.1.1) := by
    apply ((Poly.atom (u-margin,0)).both (Poly.atom (-u-margin,0))).change
    intro q
    change (s q.2 - q.1.2 - q.1.1 + 0 ≤ 0 ∧ -(s q.2 - q.1.2) - q.1.1 + 0 ≤ 0)
      ↔ |s q.2 - q.1.2| ≤ q.1.1
    rw [abs_le]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have test := ((k.pull scaleMap).both (w.both m.poly)).dropPlane.dropReal
  obtain ⟨d,hd,avoid⟩ := test.exclude (by
    rintro ⟨t,z,ht,hz,bad⟩
    change |s z - t| ≤ 0 at hz
    change z ∈ sectionAt m.P (0,t) at bad
    rw [m.exactAt] at bad
    exact ok t ht z (sub_eq_zero.mp (abs_nonpos_iff.mp hz)) bad)
  exact ⟨d,hd,fun e he hh t ht z hz bad => avoid e he hh ⟨t,z,ht,hz,bad⟩⟩

variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {B C D : LimitSet}

theorem Bound.strip (h : Bound T p a x A) {s : Plane →ₗ[ℝ] ℝ}
    (k : Poly (fun t => t ∈ K)) (pos : ∀ t ∈ K, 0 < t) (ok : clearOf A K s) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ K, Can T (checkAt x p a (3*t/4+e) {z | |s z - t| ≤ e}) := by
  obtain ⟨m,f⟩ := h.make
  obtain ⟨d,hd,u⟩ := uniform m k ok
  have he := half_pos hd
  refine ⟨d/2,he,fun t ht => ?_⟩
  apply (f (d/2,t) he (pos t ht)).map
  intro Y U i hc
  exact On.mono hc (fun z hz => u _ he.le (half_lt_self hd) t ht z hz)


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
