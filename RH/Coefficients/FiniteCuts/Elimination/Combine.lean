module
public import RH.Coefficients.FiniteCuts.Elimination.Family

/-! Failure sets after a product are finite unions of polyhedra.
At zero slack their logical description is exact for the constructed
upper bounds. No zero-slack mask is asserted to exist. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

def sectionAt (P : FieldSet) (t : Base) : Set Plane := {z | P (t,z)}

def join (A B C D Z : FieldSet) (q : Frame) :=
  q.2 ∈ possible (sectionAt A q.1) (sectionAt B q.1) (sectionAt C q.1)
    (sectionAt D q.1) (sectionAt Z q.1)

theorem Poly.join {A B C D Z : FieldSet}
    (a : Poly A) (b : Poly B) (c : Poly C) (d : Poly D) (z : Poly Z) :
    Poly (join A B C D Z) := by
  let fst := LinearMap.fst ℝ Frame Plane
  let snd := LinearMap.snd ℝ Frame Plane
  let θ := (LinearMap.fst ℝ Base Plane).comp fst
  let l := θ.prod snd
  let r := θ.prod (((LinearMap.snd ℝ Base Plane).comp fst) - snd)
  have h := (a.pull l).both ((b.pull r).both
    ((c.pull l).either ((d.pull r).either ((z.pull l).both (z.pull r)))))
  apply h.dropPlane.change
  intro q
  constructor
  · rintro ⟨x,ha,hb,hh⟩
    exact ⟨x,q.2-x,by abel,ha,hb,hh⟩
  · rintro ⟨x,y,eq,ha,hb,hh⟩
    have he : y = q.2 - x := by rw [eq]; abel
    subst y
    exact ⟨x,ha,hb,hh⟩

def nearZero := RegionFormula.small !₂[1,0] !₂[0,1]
def box := loose (fun _ => nearZero)

theorem axis_poly (u : Plane) : Poly (loose (fun _ => .row u 0)) := by
  let g := (innerₗ Plane u).comp (LinearMap.snd ℝ Base Plane)
  apply (Poly.atom (g-margin,0)).change
  intro q
  change ⟪u,q.2⟫ - q.1.1 + 0 ≤ 0 ↔ ⟪u,q.2⟫ ≤ 0 + q.1.1
  constructor <;> intro h <;> linarith

theorem box_poly : Poly box :=
  ((axis_poly _).both (axis_poly _)).both ((axis_poly _).both (axis_poly _))

theorem box_zero (t : ℝ) : sectionAt box (0,t) = {0} := by
  ext x
  simp [sectionAt, box, loose, nearZero, RegionFormula.small, RegionFormula.area,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl; simp

/-- Specialization to zero slack. -/
abbrev LimitSet := ℝ → Set Plane

def prodSet (a b c d : LimitSet) (t : ℝ) := possible (a t) (b t) (c t) (d t) {0}

structure Model (A : LimitSet) where
  P : FieldSet
  poly : Poly P
  exactAt : ∀ t : ℝ, sectionAt P (0,t) = A t

theorem model_family {A : LimitSet} (a : Model A) :
    ∃ f : Family, (∀ t : Base, (f t).area 0 = sectionAt a.P t) ∧
      Poly (loose f) ∧ ∀ t : ℝ, sectionAt (loose f) (0,t) = A t := by
  obtain ⟨f,hf,h⟩ := a.poly.represents
  have q : ∀ t : Base, (f t).area 0 = sectionAt a.P t := fun t => Set.ext fun x => hf (t,x)
  exact ⟨f,q,h, fun t => (q (0,t)).trans (a.exactAt t)⟩

theorem assemble {A B C D : LimitSet}
    (a : Model A) (b : Model B) (c : Model C) (d : Model D) :
    ∃ (r : Base → Request) (m : Model (prodSet A B C D)), ∀ t : Base,
      (r t).left.area 0 = sectionAt a.P t ∧ (r t).right.area 0 = sectionAt b.P t ∧
      (r t).lowLeft.area 0 = sectionAt c.P t ∧ (r t).lowRight.area 0 = sectionAt d.P t ∧
      (r t).output t.1 = sectionAt m.P t := by
  obtain ⟨f,hf,pf,f0⟩ := model_family a
  obtain ⟨g,hg,pg,g0⟩ := model_family b
  obtain ⟨u,hu,pu,u0⟩ := model_family c
  obtain ⟨v,hv,pv,v0⟩ := model_family d
  have h := pf.join pg pu pv box_poly
  have eq : ∀ t : ℝ, sectionAt (join (loose f) (loose g) (loose u) (loose v) box)
      (0,t) = prodSet A B C D t := by
    intro t
    change possible (sectionAt (loose f) (0,t)) (sectionAt (loose g) (0,t))
      (sectionAt (loose u) (0,t)) (sectionAt (loose v) (0,t)) (sectionAt box (0,t)) = _
    rw [f0,g0,u0,v0,box_zero]
    rfl
  exact ⟨fun t => ⟨f t,g t,u t,v t,!₂[1,0],!₂[0,1]⟩, ⟨_,h,eq⟩,
    fun t => ⟨hf t,hg t,hu t,hv t,rfl⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
