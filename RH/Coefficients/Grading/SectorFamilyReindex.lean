module
public import RH.Coefficients.Sectors.Presentation
public import RH.Coefficients.Grading.SectorFamilyView
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable (huv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite L'] [Finite Y] [Finite J]
  (a : Graded K L X I) (b : Graded K L' Y J)

open Panel

include huv in
private theorem graded_reindex_le (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    r.graded a ≤ r.graded b := by
  apply Costs.of_le
  rintro ⟨⟨n,d⟩,hn,h⟩
  let e := Equiv.prodCongr (Equiv.piCongrRight fun _ : Fin n => f) (Word.congr g n d)
  have hv : (b.sectorView n (g d)).comap e = a.sectorView n d := by
    rw [sectorView,sectorView,hl,hg]
    rfl
  have hc (x) : a.sector n d x = b.sector n (g d) (e x) := by
    simp only [sector,hcoeff]
    rfl
  have ne : b.sector n (g d) ≠ 0 := by
    intro eq
    exact h (funext fun z => (hc z).trans (congrFun eq _))
  refine ⟨⟨⟨n,g d⟩,hn,ne⟩,?_⟩
  filter_upwards [r.view_equiv huv e hv hc] with u hu
  have eq := congrArg (fun z : WithBot ℝ => z.unbotD 0) hu
  simp only [grade,real,view,hscore,eq,add_zero,le_refl] at eq ⊢

include huv in
theorem graded_reindex (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    r.graded a = r.graded b := by
  refine le_antisymm (r.graded_reindex_le huv a b f g hl hg hcoeff hscore)
    (r.graded_reindex_le huv b a f.symm g.symm ?_ ?_ ?_ ?_)
  · ext
    simp [hl]
  · ext
    simp [hg]
  · intro l d
    simp [hcoeff]
  · intro d
    simp [hscore]
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
