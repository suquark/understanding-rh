module
public import RH.Coefficients.FiniteCuts.Splitting.Extend

/-! The set rule commutes with restriction to either side and with
finite linear combinations, including independently installed cuts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer
variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a b : ℕ} {A B C D : LimitSet}

namespace Scene
variable {S S' : Scene T} {f g u v : S.Val} {m : ℕ}

variable {l : Line}

theorem useAt {T : Bose R L X} {P Q : Goal R L X} (h : Can T P)
    (step : ∀ {Y : Type} {U : Bose R L Y} {i : X → Y}, T.Embeds U i →
      P.holds U i → Q.holds U i) : Can T Q := by
  apply h.bind
  intro Y U i hi hp ε he
  exact ⟨_,_,id,.refl U he.le,step hi hp⟩

def Line.lo (l : Line) (t : ℝ) := {z : Plane | ⟪l.n,z⟫ ≤ l.d*t}
def Line.hi (l : Line) (t : ℝ) := {z : Plane | l.d*t ≤ ⟪l.n,z⟫}

def Line.gap (l : Line) : Frame →ₗ[ℝ] ℝ :=
  (innerₗ Plane l.n).comp pointMap - l.d • scaleMap - margin

theorem Division.filter (c : Division S p m l f u v) (ha : a ≤ m)
    (h : Valid S p a f A) :
    Valid S p a u (fun t => A t ∩ l.lo t) ∧ Valid S p a v (fun t => A t ∩ l.hi t) := by
  obtain ⟨M,k⟩ := h.make
  have lo : Poly (fun q : Frame => ⟪l.n,q.2⟫ ≤ l.d*q.1.2 + q.1.1) := by
    apply (Poly.atom (l.gap,0)).change
    intro q
    change ⟪l.n,q.2⟫ - l.d*q.1.2 - q.1.1 + 0 ≤ 0 ↔ _
    constructor <;> intro he <;> linarith
  have hi : Poly (fun q : Frame => l.d*q.1.2 + q.1.1 ≤ ⟪l.n,q.2⟫) := by
    apply (Poly.atom (-l.gap,0)).change
    intro q
    change -(⟪l.n,q.2⟫ - l.d*q.1.2 - q.1.1) + 0 ≤ 0 ↔ _
    constructor <;> intro he <;> linarith
  constructor
  · refine ⟨c.lo,⟨_,M.poly.both lo,?_⟩,fun q => ?_⟩
    · intro t
      rw [← M.exactAt]
      simp only [sectionAt, Line.lo, add_zero]
      rfl
    apply useAt (k q)
    intro Y U i emb ok
    have e := (c.sides q).rename emb
    apply (((e.pass ha ok).1).union (e.lo.lower ha)).mono
    intro z hz
    by_cases h' : z ∈ sectionAt M.P (S.t q)
    · exact Or.inr fun hz' => hz ⟨h',le_of_lt (show ⟪l.n,z⟫ < _ from hz')⟩
    · exact Or.inl h'
  · refine ⟨c.hi,⟨_,M.poly.both hi,?_⟩,fun q => ?_⟩
    · intro t
      rw [← M.exactAt]
      simp only [sectionAt, Line.hi, add_zero]
      rfl
    apply useAt (k q)
    intro Y U i emb ok
    have e := (c.sides q).rename emb
    apply (((e.pass ha ok).2).union (e.hi.lower ha)).mono
    intro z hz
    by_cases h' : z ∈ sectionAt M.P (S.t q)
    · exact Or.inr fun hz' => hz ⟨h',le_of_lt (show _ < ⟪l.n,z⟫ from hz')⟩
    · exact Or.inl h'

theorem Division.combination {I : Type} [Fintype I] {x y z : I → S.Val}
    (h : ∀ i, Division S p m l (x i) (y i) (z i)) (r : I → R) :
    Division S p m l (∑ i, r i • x i) (∑ i, r i • y i) (∑ i, r i • z i) := by
  constructor
  · intro q
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Taps.sum fun i _ => ((h i).lo q).smul _
  · intro q
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Taps.sum fun i _ => ((h i).hi q).smul _
  · intro q
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Halves.combination (fun i => (h i).sides q) r

end Scene
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
