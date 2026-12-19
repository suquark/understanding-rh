module
public import RH.Geometry.Width.Directions

/-! The integral defining Flat.width reduces to finitely many square roots.
The factor 2 in the integral of an absolute projection cancels the factor
2 from adding the support at the opposite direction. -/
@[expose] public noncomputable section
namespace RationalWidth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ArcCost OneTarget.Survey
open scoped RealInnerProductSpace Classical

lemma norm_abs (z : Plane) : Has (fun x => |⟪z,x⟫|) (2*‖z‖) := by
  have q := (unit_projection z).add (unit_projection (-z))
  have id (x : ℝ) : max x 0 + max (-x) 0 = |x| := by rw [abs_eq_max_neg]; grind
  simpa only [inner_neg_left,norm_neg,id,two_mul] using q

lemma sum_has {I : Type} (a : Finset I) (f : I → Plane → ℝ) (v : I → ℝ)
    (ok : ∀ j ∈ a, Has (f j) (v j)) :
    Has (fun z => ∑ j ∈ a, f j z) (∑ j ∈ a, v j) := by
  induction a using Finset.induction_on with
  | empty => simpa using Has.zero
  | @insert j a hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ok _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => ok i (Finset.mem_insert_of_mem hi)))

lemma hinge_has (q : ℚ) :
    Has (fun x : Plane => |x 1 - (q:ℝ)*x 0|) (2 * Real.sqrt (1+(q:ℝ)^2)) := by
  let z : Plane := !₂[-(q:ℝ),1]
  have nz : ‖z‖ = Real.sqrt (1+(q:ℝ)^2) := by
    rw [←Real.sqrt_sq (norm_nonneg z),plane_norm_sq]
    simp [z,add_comm]
  have proj (x : Plane) : ⟪z,x⟫ = x 1 - (q:ℝ)*x 0 := by
    simp [plane_inner,z,sub_eq_add_neg,add_comm]
  simpa only [proj,nz] using norm_abs z

variable {s : Sites} (hs : s.Nonempty)

def weight : ℝ := (intercept hs : ℝ) +
    ∑ q ∈ crossings s, (halfJump hs q:ℝ) * Real.sqrt (1+(q:ℝ)^2)

lemma fan_has : Has (fun z : Plane => fan hs (z 0) (z 1)) (2*weight hs) := by
  have h₀ := (norm_abs axis).scale (intercept hs:ℝ)
  simp only [axis_inner,norm_axis,mul_one] at h₀
  rw [weight,mul_add,Finset.mul_sum,mul_comm 2 (intercept hs:ℝ)]
  apply h₀.add
  apply sum_has _ (fun q z => (halfJump hs q:ℝ)*|z 1 - (q:ℝ)*z 0|)
  intro q _
  rw [mul_left_comm]
  exact (hinge_has q).scale _

lemma support_eq (z : Plane) :
    Flat.Cap.support (s.image site) z = support hs (z 0) (z 1) := by
  rw [Flat.Cap.support,dite_eq_left (hs.image _)]
  refine (Finset.sup'_image (hs.image site) (fun p => ⟪p,z⟫)).trans ?_
  simp [Function.comp_def,plane_inner,site,support]

theorem exact_width :
    Flat.width (s.image site) = weight hs + weight (opposite_nonempty hs) := by
  have trueValue := Flat.Cap.planar (s.image site)
  have calcValue := (fan_has hs).add (fan_has (opposite_nonempty hs))
  have e (x : Plane) : Flat.Cap.support (s.image site) x + Flat.Cap.support (s.image site) (-x) =
      fan hs (x 0) (x 1) + fan (opposite_nonempty hs) (x 0) (x 1) := by
    rw [support_eq hs,support_eq hs]
    have h := directions hs (x 0) (x 1)
    rw [span,mirror hs] at h
    exact h
  have twice := trueValue.add trueValue.antipode
  simp_rw [e] at twice
  linarith only [twice.unique calcValue]

end RationalWidth
