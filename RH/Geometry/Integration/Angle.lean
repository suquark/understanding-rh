module
public import RH.Geometry.Integration.Selectors
public import RH.Geometry.Width.Axis

@[expose] public noncomputable section
open Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace Classical
namespace ArcCost

lemma Pieces.line (v : Plane) : Pieces (fun P => ⟪v,P⟫) := by
  have e : (fun P => ⟪v,P⟫) = ((Pair.mk v 0) : Plane → ℝ) := by ext;simp
  rw [e];exact pair _

lemma Pieces.cut_le {f g : Plane → ℝ} (p : Plane) (a : Pieces f) (b : Pieces g) :
    Pieces (fun P => if ⟪p,P⟫ ≤ 0 then f P else g P) := by
  simpa only [Pair.mk_apply, add_zero,Bool.false_eq_true,ite_false] using select ⟨p,0⟩ a b false

lemma Pieces.cut_lt {f g : Plane → ℝ} (p : Plane) (a : Pieces f) (b : Pieces g) :
    Pieces (fun P => if ⟪p,P⟫ < 0 then f P else g P) := by
  simpa only [Pair.mk_apply, add_zero,ite_true] using select ⟨p,0⟩ a b true

lemma aperture_angles :
    Pieces ({P : Plane | 0 < P 0 ∧ 2*P 0 ≤ P 1 ∧ P 1 ≤ 3*P 0}.indicator (fun P => P 0)) := by
  have h := Pieces.cut_lt (-axis) (Pieces.cut_le !₂[2,-1] (Pieces.cut_le !₂[-3,1]
    (Pieces.line axis) (Pieces.const 0)) (Pieces.const 0)) (Pieces.const 0)
  convert h using 1
  funext P
  simp [Set.indicator, plane_inner,axis]
  split_ifs <;> grind

lemma cone_angles :
    Pieces ({P : Plane | 0 < P 0 ∧ P 0 < P 1}.indicator (fun P => P 1-P 0)) := by
  have h := Pieces.cut_lt (-axis) (Pieces.cut_lt !₂[1,-1] (Pieces.line !₂[-1,1])
    (Pieces.const 0)) (Pieces.const 0)
  convert h using 1
  funext P
  simp [Set.indicator,plane_inner,axis]
  split_ifs <;> grind

theorem unit_projection (v : Plane) : Has (fun P => max ⟪v,P⟫ 0) ‖v‖ := by
  have i := charge_total (r:=1) one_pos (p:=⟨v,0⟩) le_rfl
  simpa [Has,circle,charge,Pair.apply_def,arc,root,posPart_def] using i

namespace Has
variable {f g : Plane → ℝ} {u v : ℝ}

lemma add (h : Has f u) (k : Has g v) : Has (fun P => f P + g P) (u+v) :=
  circle.add h k
lemma sub (h : Has f u) (k : Has g v) : Has (fun P => f P - g P) (u-v) :=
  circle.sub h k
lemma scale (h : Has f u) (c : ℝ) : Has (fun P => c*f P) (c*u) :=
  circle.scale h c

lemma zero : Has (fun _ => 0) 0 := circle.zero

lemma compare (h : Has f u) (k : Has g v) (i : ∀ P, f P ≤ g P) : u ≤ v :=
  circle.compare h k (fun _ _ => i _)

lemma antipode (h : Has f u) : Has (fun P => f (-P)) u := by
  apply Total.congr (circle.turn h)
  intro x _
  split
  · congr 1; ext i; fin_cases i <;> simp [point]
  · congr 1; ext i; fin_cases i <;> simp [point]
end Has
end ArcCost
