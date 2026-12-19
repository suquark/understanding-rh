module
public import RH.Digits.Residues.Survey.ResidueRecover
public import RH.Prices.Places.Sensors.SectorRaw

/-! The raw list depends only on two sets of integer degrees, the integer
factors, rational sites, and the supplied scalar shifts. An entry which
vanishes modulo the requested prime must be dropped. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
open ExactPrice ExactPrice.Residue
namespace SectorSchema.Raw
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window Graded

variable {L X I : Type} (a : Raw L X I)
abbrev Slot (X I : Type) := Σ _ : ℕ, Deg X I

def reduce (p : ℕ) [Fact p.Prime] (t : Slot X I) :=
  let b := a.table t.1 t.2
  Rows.emit b.labels b.read (a.entries t.1 t.2) (a.grid t.1 t.2) p

def item (p : ℕ) [Fact p.Prime] (δ : Slot X I → Amount)
    (t : Slot X I) : Option (Sample p) :=
  if hn : 0 < t.1 then
    (a.reduce p t).map fun l => ⟨l,t.1,hn,δ t⟩
  else none

def samples (p : ℕ) [Fact p.Prime] (δ : Slot X I → Amount) (B : ℕ) :
    List (Sample p) :=
  (a.level B).filterMap (a.item p δ)

variable (T : Bose (𝓞 ℚ) L X) (t : ℝ)

/-- The same table can be read before and after reduction. -/
structure Fits (b : Raw L X T.I) : Prop where
  cols : DigitLabels.Shows b.data.cols T.label.center
  term : ∀ l i, LinearRow.poly (b.factor l i) = T.tap i l
  rows : ∀ x, Survey.site ![b.row x,0] = (T.graded t 1).row x
  taps : ∀ i, Survey.site ![b.tap i,0] = (T.graded t 1).tap i

namespace Fits
variable {T : Bose (𝓞 ℚ) L X} {t : ℝ} {b : Raw L X T.I} (h : Fits T t b)
include h

theorem coordinates {n : ℕ} (x : Inputs.Pos L X T.I n) :
    Survey.site (b.point x) = Inputs.site (T.graded t 1) x := by
  rcases x with ⟨j,c|x|i⟩
  · rfl
  · exact h.rows x
  · exact h.taps i

theorem shows [Finite X] (n : ℕ) (d : Deg X T.I) :
    Offset.Columns.Shows (b.table n d).read (Survey.site ∘ b.grid n d)
      ((T.graded t 1).sectorView n d) := by
  have eq : Survey.site ∘ b.grid n d = (b.table n d).u (T.graded t 1) :=
    funext fun i => h.coordinates ((b.table n d).tags.get i)
  rw [eq]
  exact (b.table n d).shows _ h.cols

theorem entries (n : ℕ) (d : Deg X T.I) (y : Entry L n d) :
    (T.graded t 1).sector n d y = (b.entries n d y : 𝓞 ℚ) := by
  simp only [Graded.sector,Raw.entries,coef,Int.cast_prod]
  congr 1
  funext j
  exact (LinearRow.value T b.rows b.taps (b.factor _) _ t _ (h.term _)).symm

end Fits
end SectorSchema.Raw
end
