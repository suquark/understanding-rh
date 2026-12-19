module
public import RH.Prices.Fractions.Draw

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J L : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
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

instance live : g.tests.NeBot := by
  constructor
  intro e
  have bad : ∀ᶠ _ in g.tests, False := by rw [e];simp
  obtain ⟨_,k⟩ := (g.holds.mp bad).exists
  exact k.exists.choose_spec

lemma old {P : Distance I → Prop} (can : Retained K P) (h : A.sees P) :
    ∀ᶠ d in g.tests, P (d.pull src) :=
  g.holds.mpr (Eventually.of_forall fun s => can (g.keep s) h)

variable [Fintype I] [Fintype L]

lemma metric : ∀ᶠ d in g.tests, IsPseudo d :=
  g.holds.mpr (Eventually.of_forall fun s => (g.page s).meaning.mono fun _ m => onList m _)

omit [Fintype I] [Fintype L] in
lemma useSheet (i : L) (J : Type) [Fintype J] (f : J → V) (P : Distance J → Prop)
    (all : ∀ G : Filter (Obj K J → ℝ), G.NeBot → Sheet G id → ∀ᶠ p in G, P (distTable p)) :
    ∀ᶠ d in g.tests, P ((view o z x i d).pull f) := by
  apply g.holds.mpr
  apply Eventually.of_forall
  intro s
  let j := g.atSite s ∘ site o z x i ∘ f
  let C := (g.page s).read j 1 zero_le_one
  have p : C.sees P := all C.rows C.live C.laws
  have r := Rows.read_iff.mp p
  simp only [one_mul] at r
  exact r

end Diagram

namespace Diagram
variable {x p : Bool → I} [Fintype I] (g : Diagram A o z x)

lemma together (gap : ∀ i, ExactHalf A o (x i) z (p i) q) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∀ᶠ d in g.tests, d (site o z x false (mix t (0,0) (0,1)))
      (site o z x true (mix t (0,0) (0,1))) = 0 := by
  apply g.holds.mpr
  let u := mix t (0,0) (0,1)
  have hu : u ∈ U := inside (by norm_num [U]) (by norm_num [U]) ht
  filter_upwards [eventually_ge_atTop ({u} : Finset V)] with s h
  have part (i : Bool) : (g.page s).sees fun d =>
      Between d (g.atSite s (src o)) (g.atSite s (src z)) (g.atSite s (site o z x i u)) t := by
    obtain ⟨ho,_,hz⟩ := vertices (g.page s) (g.atSite s (src o)) (g.atSite s (src (x i)))
      (g.atSite s (src z))
    exact (g.sharp s).onLine ((gap i).keep (g.keep s)) ht ho hz
      (g.has s i u (h (by simp)) hu)
  exact same (g.sharp s) ht (part false) (part true)

end Diagram


theorem Diagram.chart [Fintype I] [Fintype L] (g : Diagram A o z x)
    (gap : ∀ i, ExactHalf A o (x i) z (p i) q) {M : ℝ}
    (cap : A.sees fun d => ∀ i j, d i j ≤ M) (i : L) :
    Chart g.tests (view o z x i) (max 1 (2*M)) where
  one := le_max_left ..
  routes ε he := g.holds.mpr (Eventually.of_forall fun s =>
    (FiniteRoutes.routes (g.page s).laws (g.page s).cap he).mono fun _ r =>
      pulledRoutes r (g.atSite s ∘ site o z x i))
  bound := by
    intro a b ha hb
    apply g.holds.mpr
    filter_upwards [eventually_ge_atTop ({a,b} : Finset V)] with s h
    have size (u : V) (w : u ∈ s) (hu : u ∈ U) :
        (g.page s).sees fun d => d (g.atSite s (src o)) (g.atSite s (site o z x i u)) ≤ M :=
      (g.has s i u w hu).radius (g.sharp s)
        ((g.keep s).le (fun d => d o (x i)) (fun _ => M) (cap.mono fun _ m => m o (x i)))
        ((g.keep s).le (fun d => d o z) (fun _ => M) (cap.mono fun _ m => m o z))
    filter_upwards [(g.page s).meaning,size a (h (by simp)) ha,size b (h (by simp)) hb]
      with d m u v
    have r := m.triangle (g.atSite s (site o z x i a)) (g.atSite s (src o))
      (g.atSite s (site o z x i b))
    rw [m.comm _ (g.atSite s (src o))] at r
    exact (r.trans ((add_le_add u v).trans_eq (two_mul M).symm)).trans (le_max_right ..)
  parallel := by
    intro a b c e ha hb hc he t ht eq
    apply g.holds.mpr
    filter_upwards [eventually_ge_atTop ({a,b,c,e} : Finset V)] with s h
    exact (g.sharp s).parallelMarks ((gap i).keep (g.keep s))
      (g.has s i a (h (by simp)) ha) (g.has s i b (h (by simp)) hb)
      (g.has s i c (h (by simp)) hc) (g.has s i e (h (by simp)) he) ht eq

end InsertRows
