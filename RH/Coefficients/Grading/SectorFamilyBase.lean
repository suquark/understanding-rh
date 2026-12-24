-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.JPlane
public import RH.Geometry.Sharing.Bounds.PaperCancel
public import RH.Prices.Views.Restrictions

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

def grade (A : Graded K L X I) (a : A.LiveTest) (u : Ω) : ℝ :=
  let n := a.val.1
  let d := a.val.2
  let Y := A.sectorView n d
  (r.real Y.layout (Y.expand (A.sector n d)) u + A.score d) / n

def graded (A : Graded K L X I) : Panel G := showRows G (r.grade A)

def bose (j : R →+* K) (t : ℝ) (T : Bose R L X) :=
  r.graded ((T.map j).graded t)
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
