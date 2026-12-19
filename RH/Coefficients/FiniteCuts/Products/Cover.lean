module
public import RH.Coefficients.FiniteCuts.Products.Product
public import Mathlib.Tactic.Linarith

/-! The inequalities for one product use four finite unions of polyhedra.
Choose all walls before evaluating any of the input profiles. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Bose Set

/-- A finite formula with weak inequalities, intersection and union. -/
inductive RegionFormula
  | all
  | none
  | row (u : Plane) (b : ℝ)
  | both (A B : RegionFormula)
  | either (A B : RegionFormula)

namespace RegionFormula

def area (e : ℝ) : RegionFormula → Set Plane
  | all => univ
  | none => ∅
  | row u b => {x | ⟪u,x⟫ ≤ b + e}
  | both A B => A.area e ∩ B.area e
  | either A B => A.area e ∪ B.area e

/-- One line for this inequality. Its threshold is never zero. -/
def move (b e : ℝ) := if b + e/2 = 0 then b + e/3 else b + e/2

theorem shift {e : ℝ} (he : 0 < e) (b : ℝ) :
    b < move b e ∧ move b e < b + e ∧ move b e ≠ 0 := by
  unfold move
  split <;> constructor
  · linarith
  · constructor <;> linarith
  · linarith
  · exact ⟨by linarith, by assumption⟩

/-- The input list stores oriented normals and thresholds. Negative thresholds
will be reoriented before generating polynomial masks. -/
def walls (e : ℝ) : RegionFormula → List (Plane × ℝ)
  | all | none => []
  | row u b => [(u,move b e)]
  | both A B | either A B => A.walls e ++ B.walls e

theorem nonzero {e : ℝ} (he : 0 < e) (A : RegionFormula) :
    ∀ w ∈ A.walls e, w.2 ≠ 0 := by
  induction A with
  | all | none => simp [walls]
  | row u b => simpa [walls] using (shift he b).2.2
  | both A B ha hb | either A B ha hb =>
    intro w hw
    exact (List.mem_append.mp hw).elim (ha w) (hb w)

variable {I : Type} {D : I → Set Plane}

/-- The cells in D do not cross a listed wall. -/
def Respects (D : I → Set Plane) (l : List (Plane × ℝ)) : Prop :=
  ∀ w ∈ l, ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ⟪w.1,x⟫ < w.2 → ⟪w.1,y⟫ ≤ w.2

theorem Respects.left {l r : List (Plane × ℝ)} (h : Respects D (l++r)) :
    Respects D l := fun w hw => h w (List.mem_append_left _ hw)

theorem Respects.right {l r : List (Plane × ℝ)} (h : Respects D (l++r)) :
    Respects D r := fun w hw => h w (List.mem_append_right _ hw)

theorem encloses {e : ℝ} (he : 0 < e) (A : RegionFormula)
    (hd : Respects D (A.walls e)) : Encloses D (A.area 0) (A.area e) := by
  induction A with
  | all => exact fun _ _ _ _ _ _ => trivial
  | none => exact fun _ _ _ _ _ h => h.elim
  | row u b =>
    intro i y hy x hx h
    have hle : ⟪u,x⟫ ≤ b + 0 := h
    have hlt : ⟪u,x⟫ < move b e := (add_zero b ▸ hle : ⟪u,x⟫ ≤ b).trans_lt (shift he b).1
    exact (hd (u,move b e) (by simp [walls]) i x hx y hy hlt).trans (shift he b).2.1.le
  | both A B ha hb =>
    intro i y hy x hx h
    exact ⟨ha hd.left i y hy x hx h.1, hb hd.right i y hy x hx h.2⟩
  | either A B ha hb =>
    intro i y hy x hx h
    exact Or.imp (ha hd.left i y hy x hx) (hb hd.right i y hy x hx) h

def small (u v : Plane) :=
  both (both (row u 0) (row (-u) 0)) (both (row v 0) (row (-v) 0))

theorem central {e : ℝ} (he : 0 < e) (u v : Plane)
    (hd : Respects D ((small u v).walls e)) : Encloses D {0} ((small u v).area e) := by
  intro i y hy x hx h
  obtain rfl : x = 0 := h
  exact encloses he _ hd i y hy 0 hx (by simp [small, area])

theorem small_mem (e : ℝ) (u v z : Plane) :
    z ∈ (small u v).area e ↔ |⟪u,z⟫| ≤ e ∧ |⟪v,z⟫| ≤ e := by
  simp only [small,area,mem_inter_iff,mem_ofPred_eq,zero_add,inner_neg_left,abs_le]
  constructor
  · exact fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨neg_le.mp b,a⟩,⟨neg_le.mp d,c⟩⟩
  · exact fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨b,neg_le.mpr a⟩,⟨d,neg_le.mpr c⟩⟩

end RegionFormula
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
