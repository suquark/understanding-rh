module
public import RH.Coefficients.FiniteCuts.Elimination.Certificate

/-! Any one piecewise affine tag on the original diagram supplies a finite
bound. This includes tags obtained by the Frobenius rule. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

def scaleMap : Frame →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ Base Plane)
def pointMap : Frame →ₗ[ℝ] Plane := LinearMap.snd ℝ Base Plane
def level := ((3:ℝ)/4) • scaleMap + margin

theorem level_eq (q : Frame) : level q = height q.1 := by
  change (3:ℝ)/4 * q.1.2 + q.1.1 = _
  unfold height
  ring

theorem sublevel {f : Plane → ℝ} (hf : IsPL f) :
    Poly (fun q : Frame => f q.2 ≤ height q.1) := by
  induction hf with
  | pair u =>
    let r : Row Frame := ((innerₗ Plane u.site).comp pointMap - level, u.b)
    apply (Poly.atom r).change
    intro q
    change ⟪u.site,q.2⟫ - level q + u.b ≤ 0 ↔ ⟪u.site,q.2⟫ + u.b ≤ height q.1
    rw [level_eq]
    constructor <;> intro h <;> linarith
  | sup _ _ h k =>
    apply (h.both k).change
    intro q
    exact sup_le_iff.symm
  | inf _ _ h k =>
    apply (h.either k).change
    intro q
    exact min_le_iff.symm

def low (f : PL) (t : ℝ) : Set Plane := {z | f z ≤ 3*t/4}

variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {A B C D : LimitSet}

theorem Bound.seed {f : PL} (tx : T.Taps x 0) (h : T.Tag p a x f) :
    Bound T p a x (low f) := by
  have eq : ∀ t : ℝ, sectionAt (fun q : Frame => f q.2 ≤ height q.1) (0,t) = low f t := by
    intro t
    simp [low,height,sectionAt]
  refine ⟨tx,⟨_,sublevel f.isPL,eq⟩, fun t _ _ => On.can ⟨f,h,?_⟩⟩
  intro z hz
  change ¬ f z ≤ height t at hz
  exact (lt_of_not_ge hz).le

theorem Bound.always (tx : T.Taps x 0)
    (h : ∀ g : ℝ, T.Tag p a x (.const g)) :
    Bound T p a x (fun _ => ∅) := by
  have hh : Poly (fun _ : Frame => False) := ⟨∅,by simp [valid]⟩
  exact ⟨tx, ⟨_,hh,fun _ => rfl⟩,fun t _ _ => (On.const (h (height t))).can⟩

theorem Bound.bottom (tx : T.Taps x 0) : Bound T p 0 x (fun _ => ∅) :=
  Bound.always tx (fun _ => .bottom)

theorem Bound.dvd (tx : T.Taps x 0) (h : (p : Signal R L X) ∣ x) :
    Bound T p a x (fun _ => ∅) := Bound.always tx (fun _ => .dvd h)

theorem Bound.frob {f g : PL} (tx : T.Taps x 0) (hy : T.Read y g)
    (h : (p : Signal R L X) ∣ x ^ p - y)
    (hf : ∀ z, p * f z ≤ g (p • z)) : Bound T p 1 x (low f) :=
  Bound.seed tx (.frob hy h hf)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
