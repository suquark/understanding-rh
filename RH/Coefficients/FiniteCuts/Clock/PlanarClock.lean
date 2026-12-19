module
public import RH.Coefficients.FiniteCuts.Clock.FanCuts
public import RH.Digits.Corrections.Expansion.Speed
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Corrections.Expansion.Run

/-! The plane estimates of Clock.Geometry at zero displacement of the
angular walls. Matrix algebra adapted from RH/Clock/Geometry/Observed. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Planar
open Tables Clock
variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {E : Tables.Run R L X J} {C : Type} [Fintype C]

namespace FanMaps
variable {cone : C → Set Plane} (D : FanMaps E cone)

def cut (x : Form R L) (i : C) : Form R L := D.proj i x

/-- The matrix for adding up, multiplying by a letter, and cutting again.

The cuts sum to the identity, making these matrices multiplicative and hence commuting.
The homomorphism is not assumed unital.
-/
def mat : Form R L →ₙₐ[R] Matrix C C (Module.End R (Form R L)) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft R u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]

lemma mat_apply (u x : Form R L) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl

open scoped Matrix.Module
local instance [DecidableEq C] : Module (Matrix C C (Module.End R (Form R L))) (C → Form R L) :=
  Matrix.Module.matrixModule (ι:=C) (R:=Module.End R (Form R L)) (M:=Form R L)
lemma mat_smul_cut [DecidableEq C] (u x : Form R L) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]

end FanMaps

open Clock.Geometry
variable {p : Params} {c : Clock.Geometry.Frame p} {g : Grid c}

def ending (c : Clock.Geometry.Frame p) :=
  {P : Plane | P 0 ∈ Icc (0.9:ℝ) 1.1 ∧ c.Iw.interior P}

def outside (c : Clock.Geometry.Frame p) :=
  {P : Plane | P 0 ∈ Icc (0.9:ℝ) 1.1 ∧ ¬ c.Iw.interior P}

def safe (g : Grid c) (i : g.Bin) :=
  {P : Plane | P ∈ g.fan.inside i ∨ p.Z*‖P‖ ≤ 1}

omit [Fintype C] in
lemma exact_box {P : Plane} {i : g.Bin} (h : P ∈ g.fan.cover i) : g.Box 0 i P := by
  intro _ _
  exact ⟨⟨P 0,by simp,by rwa [c.shift_id]⟩,g.end_of_cover h⟩

lemma endpoint_target {P : Plane} (h : P ∈ ending c) : c.Target (2*p.k) P :=
  c.endpoint_target h.1 h.2

lemma direct_speed {n : ℕ} {i j : g.Bin} {P Q : Plane} (hn : n < 2*p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n+1) (Q+P))
    (hj : P ∈ g.fan.cover j) (hi : Q+P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a/4 → g.time i - g.time j < p.a) ∧
    (4*p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) :=
  g.speed_box (by linarith only [rates p]) hn hq hf ht (exact_box hj) (exact_box hi)

lemma direct_gap {P : Plane} {i j : g.Bin} (hp : c.Anchor P) (ht : c.Target 0 P)
    (hj : P ∈ g.fan.cover j) (hi : i ∈ g.ends) : 2*p.k*p.a ≤ g.time i - g.time j :=
  g.gap_box (by linarith only [rates p]) hp ht (exact_box hj) hi

lemma direct_unique {P : Plane} {i j : g.Bin} (ht : c.Target 0 P) (hi : P ∈ safe g i)
    (hj : P ∈ g.fan.cover j) : i = j := by
  rcases hi with h | h
  · exact g.fan.unique h hj
  · have he : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [he,le_of_abs_le (c.tiny (Clock.Geometry.Frame.tiny_letter h)).2.1,rates p]

lemma direct_out {P : Plane} {i : g.Bin} (h : P ∈ outside c) (hi : i ∈ g.ends) :
    P ∉ safe g i := by
  rintro (hz|hz)
  · exact h.2 (g.end_inside hi hz)
  · linarith only [rates p,h.1.1, le_of_abs_le (c.tiny (Clock.Geometry.Frame.tiny_letter hz)).1]

lemma slack {n k : ℕ} (h : n ≤ k) : n*δ p ≤ k*δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates p])

lemma advance {n k : ℕ} {P : Plane} (h : n ≤ k) (hP : c.Forward n P) : c.Forward k P := by
  unfold Clock.Geometry.Frame.Forward at *
  linarith only [slack (p:=p) h,hP]

lemma retreat {n k : ℕ} {P : Plane} (h : n ≤ k) (hP : c.Target k P) : c.Target n P := by
  unfold Clock.Geometry.Frame.Target at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [slack (p:=p) h,hP]


end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
