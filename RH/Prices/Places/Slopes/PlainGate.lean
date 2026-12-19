module
public import RH.Prices.Places.Slopes.PlainArm
public import RH.Bounds.Assembly.DemandRespond
public import RH.Digits.Recovery.Signals.LabelOps

/-! A selected column produces the extra pair of variables. All loops
in this module use integer labels, signed coefficients and rationals. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Activation.Extraction DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow ExactPrice.Temperatures
namespace ExactPrice.FiniteSlopes
open Offset Offset.Enumerate Pullback

namespace Secondary
variable (Z : Finset (𝓞 ℚ))
def letters : Labels ↥Z := by
  letI : LinearOrder (𝓞 ℚ) :=
    LinearOrder.lift' (fun z : 𝓞 ℚ => z.val.num) Rat.integerIndex.injective
  exact ⟨(Finset.univ.sort (· ≤ ·)),fun x => (Finset.mem_sort _).mpr (Finset.mem_univ _),
    inferInstance⟩

def label : Data ↥Z := ⟨letters Z,[]⟩

variable {m : ℕ} (a : Fin m → Branch)

abbrev Row (m : ℕ) := Empty ⊕ (Σ _ : Fin m, Option Unit)
abbrev Tap := Empty ⊕ (Σ j, (a j).A ⊕ (Σ y : Option Unit, y.elim Empty (fun _ => (a j).B)))

def factors (l : Z) : Tap a → Factor (Row m)
  | .inl e => Empty.elim e
  | .inr ⟨j,.inl _⟩ => .both (.inr ⟨j,none⟩) (.inr ⟨j,some ()⟩) l.val.val.num
  | .inr ⟨j,.inr ⟨y,_⟩⟩ => .side (.inr ⟨j,y⟩)

def rows : Labels (Row m) :=
  sum empty (sigma (Labels.fin m) fun _ => option unit)

def taps : Labels (Tap a) :=
  sum empty (sigma (Labels.fin m) fun j =>
    sum (a j).heads (sigma (option unit) (fun
      | none => empty
      | some _ => (a j).sides)))

def raw : SectorSchema.Raw ↥Z (Row m) (Tap a) where
  data := (label Z).center
  rows := rows
  taps := taps a
  factor := factors Z a
  row
    | .inl e => Empty.elim e
    | .inr ⟨_,none⟩ => 1 / 100
    | .inr ⟨j,some _⟩ => (a j).row
  tap
    | .inl e => Empty.elim e
    | .inr ⟨j,.inl k⟩ => (a j).head k
    | .inr ⟨_,.inr ⟨none,e⟩⟩ => Empty.elim e
    | .inr ⟨j,.inr ⟨some _,k⟩⟩ => (a j).side k

def moves : Intercepts (Row m) (Tap a) := fun k d => fun
  | none => adjust (Labels.fin m) a k true d
  | some (.inl (.inl e)) => Empty.elim e
  | some (.inl (.inr ⟨_,none⟩)) => .zero
  | some (.inl (.inr ⟨i,some _⟩)) => (a i).height.loss k d
  | some (.inr (.inl e)) => Empty.elim e
  | some (.inr (.inr ⟨i,_⟩)) => (a i).height.loss k d

def sweep (p : ℕ) [Fact p.Prime] (base : Formula) (k d : ℕ) : Residue.Sweep p :=
  chargeTest p (raw Z a) (moves a k) base d

theorem congruent {l : ℕ} (a' : Fin l → Branch) (h : m = l)
    (f : ∀ i, a i = a' (i.cast h)) (p : ℕ) [Fact p.Prime] (base : Formula) (k d : ℕ) :
    sweep Z a p base k d = sweep Z a' p base k d := by
  subst l
  rw [show a = a' from funext f]

end Secondary

end ExactPrice.FiniteSlopes
end
