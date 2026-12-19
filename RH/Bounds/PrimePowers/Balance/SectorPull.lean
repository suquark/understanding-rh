module
public import RH.Bounds.PrimePowers.Balance.SectorReadout
@[expose] public noncomputable section
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Panel
variable {Ω Ω' : Type*} {G : Filter Ω} {H : Filter Ω'}
variable (row : Ω → Ω') (proj : map row G = H)

include proj in
/-- The same finite list works, with the same error. In the reverse
direction the left and right readings must both forget the extra data. -/
theorem costs_pull {α β : Type*} {A : α → Ω' → ℝ} {B : β → Ω' → ℝ} {c : ℝ} :
    Costs G (fun i u => A i (row u)) (fun i u => B i (row u)) c ↔ Costs H A B c := by
  rw [← proj]
  simp only [Costs,eventually_map]

def pull : Panel H → Panel G :=
  Quotient.map (fun a => ⟨a.ι,fun i u => a.read i (row u)⟩) (by
    intro a b h
    exact ⟨(costs_pull row proj).mpr h.1,(costs_pull row proj).mpr h.2⟩)

theorem pull_rows {α : Type} (A : α → Ω' → ℝ) :
    pull row proj (showRows H A) = showRows G (fun i u => A i (row u)) := rfl

theorem pull_value (d : ℝ) : pull row proj (value H d) = value G d := rfl

theorem pull_add : ∀ P Q : Panel H, pull row proj (P + Q) =
    pull row proj P + pull row proj Q := by
  refine ind ?_
  intro α A
  refine ind ?_
  intros
  rfl

theorem pull_le : ∀ P Q : Panel H, pull row proj P ≤ pull row proj Q ↔ P ≤ Q := by
  refine ind ?_
  intro α A
  refine ind ?_
  intro β B
  rw [pull_rows,pull_rows,le_rows,le_rows]
  exact costs_pull row proj

theorem pull_mono : Monotone (pull row proj) :=
  fun P Q h => (pull_le row proj P Q).mpr h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Panel
end
