module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Defs
import RH.Coefficients.Sectors.Basic
import RH.Coefficients.Sectors.Presentation
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
import Mathlib.Topology.Order.WithTop


/-!
# Placement of degree legs

Joint convexity and translation invariance follow sectorwise. Keep
placements of classical label information fixed.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K S L X I : Type} [Finite X] [Finite I]

/-- As in `sectorView`, temporarily with abstract sites. -/
private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)

private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
