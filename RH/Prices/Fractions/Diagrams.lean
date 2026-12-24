module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fractions.Draw

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J L : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx
variable {A : Rows K I} {B : Rows K J} {o z : I} {x : L → I} {p : L → I} {q : I}

/-- A separate finite drawing for each requested list of coordinates.
The drawings need only retain the declared comparisons at old sites. -/
structure Diagram (A : Rows K I) (o z : I) (x : L → I) where
  page : ∀ s : Finset V, Rows K (Canvas I L s)
  atSite : ∀ s : Finset V, Board I L → Canvas I L s
  sharp : ∀ s, Sharp (page s)
  keep : ∀ s, Keeps A (atSite s ∘ src) (page s)
  has : ∀ s i u, u ∈ s → u ∈ U → Mark (page s) (atSite s (src o))
    (atSite s (src (x i))) (atSite s (src z)) (atSite s (site o z x i u)) u

theorem Rows.diagram [Fintype I] [Fintype L] (A : Rows K I) (o z : I) (x : L → I) :
    Nonempty (Diagram A o z x) := by
  choose g f b using A.draw o z x
  exact ⟨g,f,fun s => (b s).1,fun s => (b s).2.1,fun s => (b s).2.2⟩

def view (o z : I) (x : L → I) (i : L) (d : Distance (Board I L)) : Distance V :=
  d.pull (site o z x i)

namespace Diagram
variable (g : Diagram A o z x)

def tests : Filter (Distance (Board I L)) :=
  (atTop : Filter (Finset V)).bind fun s =>
    (g.page s).rows.map fun p => Distance.pull (distTable p) (g.atSite s)

lemma holds {P : Distance (Board I L) → Prop} :
    (∀ᶠ d in g.tests, P d) ↔
      ∀ᶠ s : Finset V in atTop, (g.page s).sees (fun d => P (d.pull (g.atSite s))) := by
  unfold tests
  rw [eventually_bind]
  simp only [eventually_map,Rows.sees]

lemma old {P : Distance I → Prop} (can : Retained K P) (h : A.sees P) :
    ∀ᶠ d in g.tests, P (d.pull src) :=
  g.holds.mpr (Eventually.of_forall fun s => can (g.keep s) h)

variable [Fintype I] [Fintype L]

lemma metric : ∀ᶠ d in g.tests, IsPseudo d :=
  g.holds.mpr (Eventually.of_forall fun s => (g.page s).meaning.mono fun _ m => onList m _)

end Diagram
end InsertRows
end
