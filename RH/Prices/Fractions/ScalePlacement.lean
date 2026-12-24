module
public import RH.Prices.Fractions.ScaleRows
public import RH.Prices.Planar.FiniteSeed

/-! The same prices give the side lengths, a finite grid and the tests
on every placement in that grid. The grid estimate is a hypothesis. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

open FiniteRoutes
namespace Uniform

def GridEstimate (K : Type) [Field K] : Prop :=
  ∀ {G : Filter (Row K)}, G.NeBot → Regular G →
    ∀ k, 0 < k → ∀ x y : ↥(grid k), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in G, |metric w x y ^ 2 - gram (metric w) x y| ≤ ε

lemma Regular.seed {G : Filter (Row K)} [G.NeBot] {r : ℝ}
    (h : Regular G) (estimate : GridEstimate K)
    (hr : 0 < r) (wide : ∀ᶠ w in G, Wide (metric w) r) :
    (ShortFit.allowedKit K).Seed := by
  have chart : MetricGrid G metric :=
    ⟨h.pseudo.mono fun _ m => onList m pt, estimate inferInstance h⟩
  apply chart.seed hr wide
  intro J _ f P every
  let B : Rows K Plane := ⟨G,inferInstance,h.laws,h.bounded⟩
  let C := B.read (pt ∘ f) 1 zero_le_one
  have p : C.sees P := every C.rows C.live C.laws
  have e := Rows.read_iff.mp p
  simp only [one_mul] at e
  exact e

end Uniform
namespace Diagram
open InsertRows.Uniform

variable [Fintype I] (B : Diagram A o z (fun _ : Unit => x))

lemma wide_scales {r : ℝ} (half : ExactHalf A o x z p q)
    (h : ∀ᶠ d in B.tests, Wide (distance (o:=o) (z:=z) (x:=x) d) r) :
    ∀ᶠ w in B.scales, Wide (Uniform.metric w) r := by
  apply (B.at_scales (P:=fun D => Wide (Distance.pull D pt) r)).mpr
  have ho : ((0,0) : V) ∈ U := by norm_num [U]
  have hx : ((1,0) : V) ∈ U := by norm_num [U]
  have hz : ((0,1) : V) ∈ U := by norm_num [U]
  filter_upwards [B.recover half ho hx,B.recover half ho hz,B.recover half hx hz]
    with m l i j
  filter_upwards [l,i,j,h] with d a b c w
  dsimp only [Wide,Distance.pull]
  rw [a,b,c]
  exact w

end Diagram
end InsertRows
end
