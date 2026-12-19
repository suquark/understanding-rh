module
public import RH.Coefficients.FiniteCuts.Products.Cover

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Bose Set RegionFormula

/-- The first two fields bound failure for the requested tag on each input.
The second two bound failure for the two lower tags. -/
structure Request where
  left : RegionFormula
  right : RegionFormula
  lowLeft : RegionFormula
  lowRight : RegionFormula
  axis1 : Plane
  axis2 : Plane

namespace Request

def center (r : Request) := small r.axis1 r.axis2
def lines (r : Request) (e : ℝ) := r.left.walls e ++ (r.right.walls e ++
  (r.lowLeft.walls e ++ (r.lowRight.walls e ++ r.center.walls e)))

def output (r : Request) (e : ℝ) :=
  possible (r.left.area e) (r.right.area e)
    (r.lowLeft.area e) (r.lowRight.area e) (r.center.area e)

theorem good (r : Request) {e : ℝ} (he : 0 < e) : ∀ l ∈ r.lines e, l.2 ≠ 0 := by
  intro l hl
  simp only [lines, List.mem_append] at hl
  rcases hl with h | h | h | h | h
  · exact nonzero he _ _ h
  · exact nonzero he _ _ h
  · exact nonzero he _ _ h
  · exact nonzero he _ _ h
  · exact nonzero he _ _ h

theorem apply {R L X I : Type} [CommRing R] [Fintype I]
    {T : Bose R L X} {p a b : ℕ} {G e : ℝ} {x y : Signal R L X}
    {D : I → Set Plane} {u v : I → Signal R L X}
    (r : Request) (he : 0 < e) (hg : 0 < G)
    (hd : Respects D (r.lines e)) (hx : Split T G D x u) (hy : Split T G D y v)
    (ax : On T p (a+b) G (r.left.area 0)ᶜ x)
    (ay : On T p (a+b) G (r.right.area 0)ᶜ y)
    (lx : On T p a G (r.lowLeft.area 0)ᶜ x)
    (ly : On T p b G (r.lowRight.area 0)ᶜ y) :
    On T p (a+b) G (r.output e)ᶜ (x*y) := by
  have hc := central he r.axis1 r.axis2 hd.right.right.right.right
  exact hx.product hy hg ax ay lx ly
    (encloses he _ hd.left) (encloses he _ hd.right.left)
    (encloses he _ hd.right.right.left) (encloses he _ hd.right.right.right.left)
    hc hc

end Request
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
