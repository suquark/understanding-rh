module
public import RH.Coefficients.FiniteCuts.Clock.Agreement
public import RH.Digits.Corrections.Evaluate.ClockGrid

/-! The input and output of a job use the same label functions.
The line list and all auxiliary polynomial variables are local to the proof. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Planar
open Tables Clock
variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {E : Tables.Run R L X J} {C : Type} [Fintype C]
open Clock.Geometry
variable {p : Params} {c : Clock.Geometry.Frame p} {g : Grid c}

open Scene Arithmetic
structure Test (R L X : Type) [CommRing R] where
  T : Catalogue R L X
  K : Set ℝ
  pos : ∀ t ∈ K, 0 < t

namespace Test

variable (D : Test R L X) {i m : ℕ} {f : L → R} {F : Set Plane}

def atLevel (i : ℕ) (f : L → R) (F : Set Plane) : Prop :=
  ∃ A, Stable D.T D.T.p i f A ∧
    ∀ t ∈ D.K, ∀ z ∈ A t, t⁻¹ • z ∈ F

def data (m : ℕ) (lines : J → Line) : Tables.Run R L X J :=
  ⟨D.T,D.T.p,m,lines,D.K,D.pos⟩

theorem exchange (lines : J → Line) (hi : i ≤ m) :
    D.atLevel i f F ↔ inside (D.data m lines) i (MvPolynomial.C f) F := by
  unfold inside data
  simp only [min_eq_left hi]
  constructor
  · rintro ⟨A,a,b⟩
    exact ⟨A,Proves.beginAt a,b⟩
  · rintro ⟨A,a,b⟩
    exact ⟨A,a.finish,b⟩

abbrev Index (g : Grid c) := (Option (Fin (g.n+1))) ⊕ Bool

def lines (g : Grid c) : Index g → Line
  | .inl none => ⟨g.fan.x,0,le_rfl⟩
  | .inl (some j) => ⟨g.fan.y - g.fan.cut j • g.fan.x,0,le_rfl⟩
  | .inr false => ⟨axis,p.a/4,by linarith only [rates p]⟩
  | .inr true => ⟨axis,4*p.b,by linarith only [rates p]⟩

def bands (g : Grid c) : BandLines (D.data p.m (lines g)) p where
  lo := .inr false
  hi := .inr true
  left Q := by simp [data,lines,Line.lo,axis_inner]
  right Q := by simp [data,lines,Line.hi,axis_inner]
  low Q := by simp [data,lines,Line.lo,axis_inner]
  high Q := by simp [data,lines,Line.hi,axis_inner]

def walls (g : Grid c) : WallList (D.data p.m (lines g)) g.fan where
  base := .inl none
  atRay k := .inl (some k)
  first := rfl
  ray _ := rfl

theorem lift {u : Letter p.B → L → R} {γ : R}
    {y r : L → R} {a : Angles} (ha : a.Exact c) (hγ : IsUnit γ)
    (letter : ∀ i, D.atLevel p.m (u i) {Q | c.Letter Q})
    (square : u .bit * u .bit = u .bit)
    (pad : ∀ i, u (.low i) - u (.pad i) = γ • u .bit)
    (pass : ∃ j, D.atLevel 1 (u (.low j)) {Q | ¬ (p.a / 4 ≤ Q 0 ∧ Q 0 ≤ 4*p.b)})
    (hy : D.atLevel p.m y {P | c.Anchor P})
    {expr : Expr (Angles.sheet ha).Bin (Letter p.B)}
    (correct : IsCorrection p (Angles.sheet ha).time expr)
    (ht : Trace (fun i x => D.atLevel p.m x (safe (Angles.sheet ha) i)) u y
      expr (Angles.sheet ha).ends r) :
    D.atLevel p.m (γ ^ p.d • (u .bit * y) - r) (ending c)ᶜ ∧
    D.atLevel p.m r (outside c)ᶜ := by
  let g := Angles.sheet ha
  let E := D.data p.m (lines g)
  let φ : (L → R) →+* Form R L := MvPolynomial.C
  have smul (b : R) (z : L → R) : φ (b • z) = b • φ z := by
    change MvPolynomial.C _ = _ • (MvPolynomial.C z : Form R L)
    exact map_smul (IsScalarTower.toAlgHom R (L → R) (Form R L)) b z
  have send (x : L → R) (H : Set Plane) :
      D.atLevel p.m x H ↔ inside E E.m (φ x) H := D.exchange (lines g) le_rfl
  have inp : Package E c γ (fun l => φ (u l)) := by
    refine ⟨fun i => (send _ _).mp (letter i),?_,?_,?_⟩
    · rw [← map_mul,square]
    · intro i
      rw [← map_sub,pad,smul]
    · have hm : 1 ≤ p.m := by
        have hb : 0 < p.B := lt_of_lt_of_le (lt_of_lt_of_le (by decide) p.q_lower) p.B_lower
        exact lt_of_lt_of_le (pow_pos hb _) p.m_lower
      obtain ⟨j,hj⟩ := pass
      exact ⟨j,(D.exchange (lines g) hm).mp hj⟩
  have tr : Trace (held E g) (fun l => φ (u l)) (φ y) expr g.ends (φ r) :=
    ht.map φ (fun _ x hx => (send x _).mp hx)
  have out := Planar.trace (g:=g) (D.walls g).maps rfl (D.bands g) hγ inp ((send _ _).mp hy) correct tr
  rw [send,send,map_sub,smul,map_mul]
  exact out


end Test
end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
