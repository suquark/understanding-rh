module
public import RH.Geometry.Integration.Angle
public import RH.Geometry.Integration.Shell

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace ArcCost

variable {ρ f g : Plane → ℝ} {m w a b : ℝ}

/-- The interval a ≤ ρ ≤ b may describe a strip. The function ρ may
vanish or take negative values on some rays. -/
def bandCost (ρ f : Plane → ℝ) (a b : ℝ) : Plane → ℝ :=
  (ρ ⁻¹' Icc a b).indicator f

structure Annulus (ρ f : Plane → ℝ) (m : ℝ) : Prop where
  level : Pieces ρ
  bill : Pieces f
  circle : Has f m
  nn : ∀ P, 0 ≤ f P
  stretch : ∀ r, 0 < r → ∀ P, ρ (r • P) = r * ρ P
  linear : ∀ r, 0 < r → ∀ P, f (r • P) = r * f P
  top : ∀ P, ‖P‖ = 1 → ρ P ≤ 1

lemma Pieces.gate (h : Pieces ρ) (hf : Pieces f) (y : ℝ) :
    Pieces (fun P => if y ≤ ρ P then f P else 0) := by
  apply h.branch hf (fun z v => if y ≤ z then v else 0)
  intro p q
  let c : Pair := ⟨0,y⟩
  have hc (P : Plane) : c P = y := by simp [c]
  simpa only [Bool.false_eq_true,ite_false,Pair.sub_apply,sub_nonpos,hc] using
    select (c-p) (pair q) (const 0) false

lemma point_one (x : ℝ) : ‖point 1 x‖ = 1 := by simp [point_norm]

lemma point_mul (r x : ℝ) : point r x = r • point 1 x := by simp [point]

/-- Only rays meeting the open angle interval enter the elementary comparison. -/
theorem Budget.extend {R : ℝ} (h : Budget (inside g R) m)
    (o : ∀ r, 0 < r → R < r → ∀ x ∈ Ioo (0 : ℝ) (2*π), g (point r x) ≤ 0) :
    Budget g m := by
  obtain ⟨b,hb,u⟩ := h
  refine ⟨b,hb,fun r hr => ?_⟩
  obtain ⟨l,c,h⟩ := u r hr
  refine ⟨l,c,fun x hx => ?_⟩
  have b := h x hx
  simp only [inside,point_norm,abs_of_pos hr] at b
  split at b
  · exact b
  next e => exact (o r hr (lt_of_not_ge e) x hx).trans b

lemma Allowance.weaken {v : ℝ} (u : Allowance f v) (le : ∀ P, g P ≤ f P) :
    Allowance g v := by
  intro w hw
  obtain ⟨y,h,e⟩ := u _ hw
  exact ⟨_,h.mono le,e⟩

lemma Annulus.mpos (u : Annulus ρ f m) : 0 ≤ m :=
  circle.nonneg u.circle fun _ => u.nn _

lemma Annulus.on_ray (u : Annulus ρ f m) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    bandCost ρ f a b (point r x) =
      if a ≤ r*ρ (point 1 x) ∧ r*ρ (point 1 x) ≤ b then r*f (point 1 x) else 0 := by
  simp only [bandCost,indicator,mem_preimage,mem_Icc,point_mul r,u.stretch r hr,u.linear r hr]

end ArcCost
