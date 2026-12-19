module
public import RH.Digits.Residues.Survey.ResidueRoster
public import RH.Digits.Recovery.Signals.LabelOps
public import RH.Digits.Comparison.Gain

/-! At the final site one column carries the tuple of all integer outputs. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified
namespace ExactPrice.Offset

variable {L : Type} (d : Data L) {n : ℕ} (z : Fin n → L → 𝓞 ℚ)
def lastPoint : Watch.Grid := ![1/100,0]

theorem last_eq : ExactSites.point lastPoint = finalSite := by
  change ExactSites.point (Sites.horizontal _) = _
  rw [Sites.horizontal_eq,finalSite]
  norm_num

def withSignals {n : ℕ} (table : Data L) (z : Fin n → L → ℤ) : Data L :=
  ⟨table.labels,table.cols ++ [Column.output table.labels lastPoint (fun x i => z i x)]⟩

def copied := withSignals d (fun j x => (z j x).val.num)

theorem copied_ok {V : View Plane L} (h : Shows d.cols V.center) :
    Shows (copied d z).cols (V ⊔ View.copy finalSite (fun l i => z i l)).center := by
  have eq : View.copy finalSite (fun l i => z i l) =
      View.copy (ExactSites.point lastPoint) (fun l i => (z i l).val.num) := by
    rw [last_eq]
    ext s x y
    simp only [View.rel_copy,funext_iff]
    exact ⟨fun e a i => congrArg (fun w : 𝓞 ℚ => w.val.num) (e a i),
      fun e a i => Rat.integerIndex.injective (e a i)⟩
  rw [eq,show ∀ W : View Plane L, (V ⊔ W).center = V.center ⊔ W from
    fun W => sup_right_comm V W _]
  exact h.join (DigitLabels.one d.labels _ _)

end ExactPrice.Offset
end
