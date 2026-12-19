module
public import RH.Prices.Places.Correction.WApply
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

variable {Y : Type*}
def Line.subst (f : Y → Line X) : Line Y → Line X
  | .var i => f i
  | .fixed a => .fixed a
  | .sub g h => .sub (subst f g) (subst f h)
  | .mul a g => .mul a (subst f g)

lemma Line.val_subst (f : Y → Line X) (x : X → ℝ) (g : Line Y) :
    (g.subst f).val x = g.val (fun y => (f y).val x) := by
  induction g <;> simp_all [subst]

theorem Settled.linear {G : Filter Ω} {A : Ω → X → ℝ} (h : Settled G A)
    (f : Y → Line X) :
    Settled G (fun u y => (f y).val (A u)) := by
  intro r v
  let t := r.image (fun s => s.image (Line.subst f))
  have eq (x : X → ℝ) (δ : ℝ) : Accept t x δ ↔ Accept r (fun y => (f y).val x) δ := by
    simp [t,Accept,Fits,Line.val_subst]
  have a : Valid G A t := fun δ pos => (v δ pos).mono (fun u b => (eq ..).mpr b)
  exact (h _ a).mono fun u b => (eq ..).mp b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
