module
public import RH.Geometry.Integration.Upper
public import RH.Geometry.Width.Cell
public import RH.Geometry.Width.Axis

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace Classical
namespace ArcCost

def excess (C : Cell) (u : ℝ) (P : Plane) := max (u * P 0 - C.support P) 0

lemma cell_pieces (C : Cell) (u : ℝ) : Pieces (excess C u) := by
  let p := (Pair.mk (u • axis) 0).pl
  have e : excess C u = (⇑(p-C.support)⁺) := by
    ext P; simp [p,excess,posPart_def,real_inner_smul_left]
  rw [e]; exact Pieces.pl _

theorem cell_mass (C : Cell) (u : ℝ) : Has (excess C u) (amount (excess C u)) :=
  (cell_pieces C u).admits.has

lemma cell_nonneg (C : Cell) (u : ℝ) : 0 ≤ amount (excess C u) :=
  Has.zero.compare (cell_mass ..) fun _ => le_max_right ..

lemma horizontal : Has (fun P : Plane => max (P 0) 0) 1 := by
  simpa only [axis_inner,norm_axis] using unit_projection axis

lemma Has.sum {I : Type} (s : Finset I) (f : I → Plane → ℝ) (m : I → ℝ)
    (h : ∀ i ∈ s, Has (f i) (m i)) : Has (fun P => ∑ i ∈ s,f i P) (∑ i ∈ s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Has.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j e => h j (Finset.mem_insert_of_mem e))

def term (C : Cell) (u a b : ℝ) (P : Plane) :=
  if a ≤ P 0 ∧ P 0 ≤ b then excess C u P else 0

theorem cell_shell {C : Cell} {u v a b : ℝ} (hu : 0 ≤ u)
    (h : circle (fun x => excess C u (point 1 x)) v)
    (ha : 0 < a) (hb : a ≤ b) :
    Allowance (term C u a b) ((log b - log a) * v) := by
  have e : Annulus (fun P => P 0) (excess C u) v := by
    refine ⟨?_, cell_pieces C u, h, fun X => le_max_right .., fun _ _ _ => rfl, ?_, ?_⟩
    · simpa only [axis_inner] using Pieces.line axis
    · intro r hr P
      unfold excess
      rw [C.homog_support r hr.le, PiLp.smul_apply, smul_eq_mul,
        mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_left_comm u]
    · intro X hx
      exact (le_abs_self _).trans ((PiLp.norm_apply_le X 0).trans hx.le)
  have cap (P : Plane) (hP : P 0 ≤ b) : excess C u P ≤ u*b :=
    max_le ((sub_le_self _ (C.support_nonneg_apply P)).trans (mul_le_mul_of_nonneg_left hP hu))
      (mul_nonneg hu (ha.le.trans hb))
  convert e.upper ha hb cap using 1
  ext X
  simp [bandCost,term,indicator]
end ArcCost
