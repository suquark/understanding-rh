module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion
public import RH.Coefficients.Sectors.Word

/-!
# Sectors and pressure
## Definitions

Graded arrays are placed tensors with two blocks of infinite *degree* legs, each
indexed by `ℕ`, carrying additive degree scores. Their ordinary legs use a centered
label system, matching the application to Bose systems.

*Sectors* are finite tensors with fixed degree totals across any number of copies.
For a positive number of copies, each nonzero sector gives a rate.
`Family.graded` uses these rates as a family of rows. To bound one
requested rate to a given accuracy, a comparison supplies a finite
list of possible responses before the prices are read.
We use unmarked arrays only. In the tag argument a scalar can be
used in place of a formal marker.

Follows ERH §8.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor Graded

/-- A graded array. Parameters:
* `K` the coefficient type.
* `L` indexes the classical labels in a centered label tensor. `label` gives the
  view; full knowledge at 0 is implicit, i.e. added automatically in `sectorView`.
* `X` and `I` index the degree legs (row legs and tap legs respectively).
* Labels and leg types `L, X, I` should be finite.

`coeff l d` is the entry at label `l` and degree tuple `d`. In interpreting as a
placed tensor, ordinary leg combinations incompatible with any label have entries
equal to zero. -/
@[ext]
structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

namespace Graded

variable {K L X I : Type} (a : Graded K L X I)

/-- Sector entries at `n` labels and a degree word. -/
def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)

variable [Finite X] [Finite I]

/-- Placement of the degree legs only. -/
def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)

@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl

/-- Sector placement, with label leg at zero. -/
def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis
