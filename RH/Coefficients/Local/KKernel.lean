module
public import RH.Coefficients.Grading.SectorFamilyTransform
public import RH.Coefficients.Payments.SectorIntegral
import all RH.Coefficients.Sectors.Kernel
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
variable {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]

include hv
theorem kernel
    (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv' : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    r.graded b ≤ r.graded a + value G η :=
  r.graded_transform hv (Graded.simple a b φ hv' U hl hp hfin hcoeff hscore)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
