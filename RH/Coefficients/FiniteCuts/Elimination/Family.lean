module
public import RH.Coefficients.FiniteCuts.Elimination.Projection
public import RH.Coefficients.FiniteCuts.Products.Apply

/-! Turn a system in (margin, scale, point) into cuts at a fixed
margin and scale. Enlargement stays linear in all four coordinates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

abbrev Base := ℝ × ℝ
abbrev Frame := Base × Plane
abbrev FieldSet := Frame → Prop
abbrev Family := Base → RegionFormula

def loose (f : Family) (q : Frame) := q.2 ∈ (f q.1).area q.1.1

def margin : Frame →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Base Plane)

def Represents (P : FieldSet) :=
  ∃ f : Family, (∀ q : Frame, q.2 ∈ (f q.1).area 0 ↔ P q) ∧ Poly (loose f)

namespace Represents

def normal (a : Frame →ₗ[ℝ] ℝ) : Plane :=
  !₂[a (0,!₂[1,0]), a (0,!₂[0,1])]

theorem decompose (a : Frame →ₗ[ℝ] ℝ) (q : Frame) :
    a q = a (q.1,0) + ⟪normal a,q.2⟫ := by
  have h : q = (q.1,0) + q.2 0 • ((0,!₂[1,0]) : Frame) + q.2 1 • ((0,!₂[0,1]) : Frame) := by
    apply Prod.ext
    · simp
    · ext i; fin_cases i <;> simp
  conv => lhs; rw [h]
  rw [map_add, map_add, map_smul, map_smul]
  simp [normal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

theorem row (r : Row Frame) : Represents (fun q => value q r ≤ 0) := by
  let f : Family := fun t => .row (normal r.1) (-(r.1 (t,0)+r.2))
  refine ⟨f,?_,(Poly.atom (r.1-margin,r.2)).change ?_⟩
  · intro q
    change ⟪normal r.1,q.2⟫ ≤ -(r.1 (q.1,0)+r.2) + 0 ↔ r.1 q + r.2 ≤ 0
    rw [decompose r.1 q]
    constructor <;> intro h <;> linarith
  · intro q
    change r.1 q - q.1.1 + r.2 ≤ 0 ↔ ⟪normal r.1,q.2⟫ ≤ -(r.1 (q.1,0)+r.2) + q.1.1
    rw [decompose r.1 q]
    constructor <;> intro h <;> linarith

variable {P Q : FieldSet}

theorem both (hp : Represents P) (hq : Represents Q) : Represents (fun q => P q ∧ Q q) := by
  obtain ⟨f,hf,f'⟩ := hp
  obtain ⟨g,hg,g'⟩ := hq
  exact ⟨fun t => .both (f t) (g t), fun q => and_congr (hf q) (hg q), f'.both g'⟩

theorem either (hp : Represents P) (hq : Represents Q) : Represents (fun q => P q ∨ Q q) := by
  obtain ⟨f,hf,f'⟩ := hp
  obtain ⟨g,hg,g'⟩ := hq
  exact ⟨fun t => .either (f t) (g t), fun q => or_congr (hf q) (hg q), f'.either g'⟩

theorem branch (b : Finset (Row Frame)) : Represents (fun q => ∀ r ∈ b, value q r ≤ 0) := by
  induction b using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => .all, by simp [RegionFormula.area], ⟨{∅}, ?_⟩⟩
    simp [valid,loose, RegionFormula.area]
  | insert r b _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (row r).both ih

end Represents

theorem Poly.represents {P : FieldSet} (hp : Poly P) : Represents P := by
  obtain ⟨f,h⟩ := hp
  rw [show P = valid f from funext fun q => propext (h q)]
  clear h
  induction f using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => .none, by simp [valid, RegionFormula.area], ⟨∅, ?_⟩⟩
    simp [valid,loose,RegionFormula.area]
  | insert b f _ ih =>
    suffices h : Represents (fun q => ∃ r ∈ insert b f, ∀ a ∈ r, value q a ≤ 0) from h
    simp only [Finset.exists_mem_insert]
    exact (Represents.branch b).either ih

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
